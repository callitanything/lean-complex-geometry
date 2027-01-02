import ComplexGeometry

/-! # Interface declaration inspection

Inspect each declaration in `CG_INTERFACE_ROOT` (default `ComplexGeometry`) and emit one JSON
record per declaration, followed by a total. The caller determines the public closure and checks
source-level properties. -/

set_option synthInstance.maxHeartbeats 20000
set_option maxHeartbeats 1000000

open Lean Meta Elab Command

namespace InterfaceCheck

/-- The library whose declarations are counted. -/
def root (s : String) : Name := s.toName

/-- The libraries copied into `vendor`. -/
def vendorRoots : List Name :=
  [`ANNS, `TauCeti, `Oka, `PaperLib, `CompactSections, `SeveralComplexVariables, `ComplexAnalysis,
    `ToMathlib, `AtiyahSinger]

def moduleRoot (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i.toNat]!).getRoot
  | none => .anonymous

/-- Recognize generated declarations only when their parent has the expected kernel kind. -/
def isGeneratedUnranged (env : Environment) (n : Name) : Bool := Id.run do
  let .str _ tail := n | return false
  if ["inj", "injEq", "sizeOf_spec"].contains tail then
    return (env.find? n.getPrefix).any ConstantInfo.isCtor
  if ["ctorIdx", "noConfusionType", "ctorElimType", "below", "brecOn"].contains tail then
    return (env.find? n.getPrefix).any ConstantInfo.isInductive
  if tail == "casesOn" then
    if let .str _ "below" := n.getPrefix then
      return (env.find? n.getPrefix.getPrefix).any ConstantInfo.isInductive
  return false

/-- Reasons declarations are omitted from the inspectable inventory. -/
structure Exclusions where
  scanned : Nat := 0
  foreignOwner : Nat := 0
  duplicate : Nat := 0
  internalOrPrivate : Nat := 0
  otherKind : Nat := 0
  reserved : Nat := 0
  generatedUnranged : Nat := 0

/-- The declarations of the library that a user can name and the omissions from that inventory. -/
def declarations (root : Name) (env : Environment) : MetaM (Array (Name × ConstantInfo) × Exclusions) := do
  let mut out := #[]
  let mut counts : Exclusions := {}
  let mut seen : NameSet := {}
  for i in [0:env.header.moduleNames.size] do
    unless (env.header.moduleNames[i]!).getRoot == root do continue
    for n in (env.header.moduleData[i]!).constNames do
      counts := { counts with scanned := counts.scanned + 1 }
      let some owner := env.getModuleIdxFor? n | throwError "missing module for {n}"
      if owner.toNat != i then
        counts := { counts with foreignOwner := counts.foreignOwner + 1 }
        continue
      if seen.contains n then
        counts := { counts with duplicate := counts.duplicate + 1 }
        continue
      seen := seen.insert n
      if n.isInternalDetail || isPrivateName n then
        counts := { counts with internalOrPrivate := counts.internalOrPrivate + 1 }
        continue
      let some c := env.find? n | throwError "missing constant {n}"
      unless c.isTheorem || c.isDefinition || c.isInductive do
        counts := { counts with otherKind := counts.otherKind + 1 }
        continue
      if isReservedName env n then
        counts := { counts with reserved := counts.reserved + 1 }
        continue
      if (← findDeclarationRanges? n).isNone then
        unless isGeneratedUnranged env n do
          throwError "declaration without source range: {n}"
        counts := { counts with generatedUnranged := counts.generatedUnranged + 1 }
        continue
      out := out.push (n, c)
  return (out, counts)

/-- The properties that are counted. -/
structure Report where
  /-- A data argument that occurs in no other part of the statement. -/
  unusedData : Bool := false
  /-- An argument that is used neither in the statement nor in the proof or body. -/
  unusedArgument : Bool := false
  /-- An instance argument that follows from the others. -/
  derivable : Bool := false
  /-- A linear coordinate `E ≃ (Fin n → ℂ)` as an argument. -/
  coordinate : Bool := false
  /-- A product splitting `E ≃ F × D` of the model space as an argument. -/
  splitting : Bool := false
  /-- Constants of the copied libraries with names of at most three letters in the written part of the
  statement, as defined by `collectWritten`. -/
  shortVendorNames : Array Name := #[]
  /-- No documentation. -/
  undocumented : Bool := false
  /-- Instance searches that reached their deterministic heartbeat limit. -/
  unknownInstances : Array (Nat × String × String) := #[]
  binders : Array String := #[]
  letBinding : Bool := false

def isLinearEquiv (t : Expr) : Option (Expr × Expr) :=
  let t := t.consumeMData
  let args := t.getAppArgs
  if t.isAppOf ``LinearEquiv && args.size > 9 then some (args[8]!, args[9]!)
  else if t.isAppOf ``ContinuousLinearEquiv && args.size > 11 then some (args[8]!, args[11]!)
  else none

/-- Build a candidate only when its type-class prerequisites can be synthesized. -/
def candidate? (c : Name) (args : Array Expr) : MetaM (Option Expr) := do
  try return some (← mkAppM c args)
  catch ex =>
    let msg ← ex.toMessageData.toString
    if msg.startsWith "failed to synthesize" &&
        (msg.splitOn "timeout").length == 1 && (msg.splitOn "maximum").length == 1 then
      return none
    throw ex

/-- Topological facts on a manifold which instance search does not find, because the scalar field or
the model space does not occur in the goal. -/
def manifoldFacts (insts : LocalInstances) : MetaM (Array Expr) := do
  let mut out := #[]
  for i in insts do
    let t ← inferType i.fvar
    if t.isAppOf ``Module.Finite then
      let k := t.getArg! 0
      if k.isConstOf ``Real || k.isConstOf ``Complex then
        if let some f ← candidate? ``FiniteDimensional.proper #[k, t.getArg! 1] then
          out := out.push f
  return out

def chartFacts (insts : LocalInstances) : MetaM (Array Expr) := do
  let mut out := #[]
  for i in insts do
    let t ← inferType i.fvar
    if t.isAppOf ``ChartedSpace then
      for c in [``ChartedSpace.locallyCompactSpace, ``ChartedSpace.locallyConnectedSpace,
          ``ChartedSpace.locallyPathConnectedSpace] do
        if let some f ← candidate? c #[t.getArg! 0, t.getArg! 2] then
          out := out.push f
  return out

/-- Run an action with the given facts as local instances. -/
partial def withFacts {α : Type} (facts : List Expr) (k : MetaM α) : MetaM α :=
  match facts with
  | [] => k
  | f :: fs => do withLetDecl `h (← inferType f) f fun _ => withFacts fs k

def isShortVendorName (env : Environment) (k : Name) : Bool :=
  match k with
  | .str _ last => vendorRoots.contains (moduleRoot env k) && last.length ≤ 3 && !k.isInternal
  | _ => false

/-- Collect the short vendored names outside implicit and instance arguments of constants and outside
the types of instance binders. Lean usually fills in the excluded positions. A name that a user writes only
in a named implicit argument, in the type of an instance binder, or in a type ascription is therefore
not reported. For an ascription such as `(⊤ : Submodule ℂ (H X))` the elaborated term keeps the name
only in an implicit argument. An
argument counts as written when the type of the function does not show its binder. Visited terms are
compared with their binder annotations, which `Expr` equality ignores. -/
partial def collectWritten (env : Environment) (e : Expr) :
    StateM (Std.HashSet ExprStructEq × NameSet) Unit := do
  if (← get).1.contains ⟨e⟩ then return
  modify fun s ↦ (s.1.insert ⟨e⟩, s.2)
  match e with
  | .const k _ => if isShortVendorName env k then modify fun s ↦ (s.1, s.2.insert k)
  | .forallE _ t b bi | .lam _ t b bi =>
    unless bi.isInstImplicit do collectWritten env t
    collectWritten env b
  | .letE _ t v b _ => collectWritten env t; collectWritten env v; collectWritten env b
  | .mdata _ b | .proj _ _ b => collectWritten env b
  | .app .. =>
    let f := e.getAppFn
    collectWritten env f
    let mut type? : Option Expr := match f with
      | .const k _ => (env.find? k).map (·.type)
      | _ => none
    for a in e.getAppArgs do
      let mut written := true
      if let some (.forallE _ _ b bi) := type? then
        written := bi.isExplicit
        type? := some b
      else
        type? := none
      if written then collectWritten env a
  | _ => pure ()

def examine (env : Environment) (n : Name) (c : ConstantInfo) : MetaM Report := do
  let mut r : Report := { letBinding := c.isTheorem && (c.type.find? Expr.isLet).isSome }
  if (← findDocString? env n).isNone then r := { r with undocumented := true }
  if c.type.getUsedConstants.any (isShortVendorName env) then
    let (_, _, found) := (collectWritten env c.type).run ({}, {})
    r := { r with shortVendorNames := found.toArray.qsort (·.toString < ·.toString) }
  let value? := c.value? (allowOpaque := true)
  forallTelescope c.type fun xs b => do
    let mut r := r
    if c.isTheorem then
      for x in xs do
        r := { r with binders := r.binders.push (← x.fvarId!.getUserName).toString }
    -- Earlier binders cannot depend on later ones. A single traversal of all domains
    -- and the result suffices, including when the expression has shared subterms.
    let mut statement := Lean.collectFVars {} b
    for x in xs do
      statement := Lean.collectFVars statement (← inferType x)
    let mut bodyVars? : Option FVarIdSet := none
    for i in [0:xs.size] do
      let x := xs[i]!
      let t ← inferType x
      let bi ← x.fvarId!.getBinderInfo
      let inStatement := statement.fvarSet.contains x.fvarId!
      let prop ← isProp t
      if !inStatement && !r.unusedArgument then
        if let some v := value? then
          if bodyVars?.isNone then
            bodyVars? := some (Lean.collectFVars {} (v.beta xs)).fvarSet
          if let some vars := bodyVars? then
            unless vars.contains x.fvarId! do r := { r with unusedArgument := true }
      if !prop && !bi.isInstImplicit then
        if let some (_, f) := isLinearEquiv t then
          if let .forallE _ domain body _ := f.consumeMData then
            if domain.isAppOf ``Fin && body.isConstOf ``Complex then
              r := { r with coordinate := true }
          if f.isAppOf ``Prod then r := { r with splitting := true }
        if c.isTheorem && !inStatement && !(← whnf t).isSort then
          r := { r with unusedData := true }
      if bi.isInstImplicit && prop && !r.derivable then
        let mut dependent : Array FVarId := #[x.fvarId!]
        for decl in (← getLCtx) do
          let inType := dependent.any decl.type.containsFVar
          let inValue := decl.value?.any fun v ↦ dependent.any v.containsFVar
          if inType || inValue then dependent := dependent.push decl.fvarId
        let insts := (← getLocalInstances).filter fun inst ↦
          !dependent.contains inst.fvar.fvarId!
        let ok ← try
            withLCtx (← getLCtx) insts do
              if (← synthInstance? t).isSome then return true
              if c.isTheorem && (t.isAppOf ``ParacompactSpace || t.isAppOf ``LocallyCompactSpace ||
                  t.isAppOf ``LocallyConnectedSpace || t.isAppOf ``LocallyPathConnectedSpace) then
                withFacts (← manifoldFacts insts).toList do
                  withFacts (← chartFacts (← getLocalInstances)).toList do
                    return (← synthInstance? t).isSome
              else return false
          catch ex =>
            let msg ← ex.toMessageData.toString
            if (msg.splitOn "(deterministic) timeout at `typeclass`").length > 1 then
              let typ := (← ppExpr t).pretty
              let typeHash := toString (hash (t.abstract (xs.extract 0 i)))
              r := { r with unknownInstances := r.unknownInstances.push (i, typ, typeHash) }
              pure false
            else throw ex
        if ok then r := { r with derivable := true }
    return r

/-- Inspect an interleaved chunk with the caller's Meta context and a fresh state. -/
def examineChunk (env : Environment) (ctx : Meta.Context)
    (chunk : Array ((Name × ConstantInfo) × Nat)) : CoreM (Array (Nat × Name × Report)) :=
  (do
    Core.resetMessageLog
    let mut reports : Array (Nat × Name × Report) := #[]
    for ((n, c), i) in chunk do
      let r ← try withCurrHeartbeats (examine env n c)
        catch e => throwError "interface inspection failed for {n}: {e.toMessageData}"
      if (← Core.getMessageLog).hasUnreported then
        throwError "interface inspection emitted a diagnostic for {n}"
      reports := reports.push (i, n, r)
    return reports : MetaM (Array (Nat × Name × Report))).run' ctx

end InterfaceCheck

open InterfaceCheck in
run_cmd liftTermElabM do
  let root := root ((← IO.getEnv "CG_INTERFACE_ROOT").getD "ComplexGeometry")
  let env ← getEnv
  let (decls, excluded) ← declarations root env
  let mut allowed : NameSet := {}
  for (n, c) in decls do
    if c.isTheorem then continue
    unless (← isInstance n) do allowed := allowed.insert n
  if root == `ComplexGeometryHRR then
    let (coreDecls, _) ← declarations `ComplexGeometry env
    for (n, c) in coreDecls do
      if c.isTheorem then continue
      unless (← isInstance n) do allowed := allowed.insert n
  -- Interleave declarations and restore the original order.
  let width := 8
  let ctx ← readThe Meta.Context
  let cancelTk? := (← readThe Core.Context).cancelTk?
  let indexed := decls.zipIdx
  let mut tasks : Array (Task (Except Exception (Array (Nat × Name × Report)))) := #[]
  for i in [0:width] do
    let chunk : Array ((Name × ConstantInfo) × Nat) :=
      indexed.filter fun (_, j) => j % width == i
    if chunk.isEmpty then continue
    let worker : Array ((Name × ConstantInfo) × Nat) →
        EIO Exception (Array (Nat × Name × Report)) ←
      liftM <| Core.wrapAsync (examineChunk env ctx) cancelTk?
    tasks := tasks.push (← EIO.asTask (worker chunk))
  let mut reports : Array (Nat × Name × Report) := #[]
  for task in tasks do
    match ← IO.wait task with
    | .ok rs => reports := reports ++ rs
    | .error e => throw e
  unless reports.size == decls.size do throwError "interface worker count mismatch"
  reports := reports.qsort (fun x y => x.1 < y.1)
  let mut unknownCount : Nat := 0
  for (((n, c), i), (j, resultName, r)) in indexed.zip reports do
    unless i == j && n == resultName do
      throwError "interface worker correspondence mismatch for {n}"
    try
      let some ranges ← findDeclarationRanges? n | throwError "missing declaration range for {n}"
      let some idx := env.getModuleIdxFor? n | throwError "missing module for {n}"
      let modName := env.header.moduleNames[idx.toNat]!
      let mut deps : Array Json := #[]
      let mut coreDeps : Array Json := #[]
      for k in c.type.getUsedConstants do
        if !allowed.contains k then continue
        if moduleRoot env k == root then
          deps := deps.push (toJson k.toString)
        else if root == `ComplexGeometryHRR && moduleRoot env k == `ComplexGeometry then
          coreDeps := coreDeps.push (toJson k.toString)
      let flags := #[ ("unusedData", r.unusedData), ("unusedArgument", r.unusedArgument),
        ("derivableInstance", r.derivable), ("coordinate", r.coordinate),
        ("splitting", r.splitting), ("shortVendorName", !r.shortVendorNames.isEmpty),
        ("undocumented", r.undocumented), ("letBinding", r.letBinding) ] |>.filterMap fun (k, v) =>
          if v then some (toJson k) else none
      let obj := Json.mkObj [("name", toJson n.toString), ("module", toJson modName.toString),
        ("kind", toJson (if c.isTheorem && env.isProjectionFn n then "field" else if c.isTheorem then "theorem"
          else if c.isDefinition then "definition" else "inductive")),
        ("line", toJson ranges.selectionRange.pos.line), ("endLine", toJson ranges.range.endPos.line),
        ("deps", toJson deps), ("coreDeps", toJson coreDeps), ("flags", toJson flags),
        ("shortVendorNames", toJson (r.shortVendorNames.map (·.toString))),
        ("binders", toJson r.binders)]
      IO.println s!"iface {obj.compress}"
      for (binder, typ, typeHash) in r.unknownInstances do
        let unknown := Json.mkObj [("name", toJson n.toString), ("instance", toJson typ),
          ("binder", toJson binder), ("typeHash", toJson typeHash),
          ("reason", toJson ("typeclass heartbeat timeout" : String))]
        IO.println s!"iface-unknown {unknown.compress}"
        unknownCount := unknownCount + 1
    catch e => throwError "interface inspection failed for {n}: {e.toMessageData}"
  let modules := env.header.moduleNames.filter (fun n ↦ n.getRoot == root) |>.map (toJson ∘ Name.toString)
  IO.println s!"iface-modules {(toJson modules).compress}"
  let exclusionJson := Json.mkObj [("scanned", toJson excluded.scanned),
    ("foreignOwner", toJson excluded.foreignOwner), ("duplicate", toJson excluded.duplicate),
    ("internalOrPrivate", toJson excluded.internalOrPrivate), ("otherKind", toJson excluded.otherKind),
    ("reserved", toJson excluded.reserved), ("generatedUnranged", toJson excluded.generatedUnranged)]
  IO.println s!"iface-excluded {exclusionJson.compress}"
  IO.println s!"iface-unknown-total {unknownCount}"
  IO.println s!"iface-total {decls.size}"
