module

import ComplexGeometry.Sheaf.Canonical.PowerModule
public import ComplexGeometry.Sheaf.Cohomology.CohomologyZero
public import ComplexGeometry.Sheaf.Module.Rank.LocalFrames
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import ComplexGeometry.Sheaf.Module.Coordinates.TupleLocalTest
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Topology.Sheaves.LocalPredicate
import CompactSections

/-!
# Holomorphic sections of a vector bundle

A holomorphic vector bundle gives a sheaf of modules of holomorphic sections.
The section sheaf and its degree-zero comparison use no transition-regularity
assumption. Local frames and the finiteness theorem use `ContMDiffVectorBundle ∞`
over the complex model.
Local trivializations give local frames of rank equal to the complex dimension
of the model fiber. Global sections compute degree-zero sheaf cohomology.
The model of the base may lie in any universe. The base, model fiber, and fibers
lie in `Type` for the sheaf of modules and its cohomology.
-/

public noncomputable section

open ComplexGeometry Bundle TopologicalSpace CategoryTheory Opposite
open scoped Manifold ContDiff Bundle Classical
namespace ComplexGeometry.BundleSections

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (F : Type) {M : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M]
  (V : M → Type) [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [FiberBundle F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ,E)]

private def extend (U : Opens M) (s : ∀ x : U, V x.val) : ∀ x, V x :=
  fun x ↦ if hx : x ∈ U then s ⟨x,hx⟩ else 0

omit [∀ x, TopologicalSpace (V x)] [∀ x, Module ℂ (V x)] in
private theorem extend_apply (U : Opens M) (s : ∀ x : U, V x.val) (x : U) :
    extend V U s x.val = s x := by
  simp [extend]

/-- A section is holomorphic when its total-space map is holomorphic. -/
@[expose] def Regular (U : Opens M) (s : ∀ x : U, V x.val) : Prop :=
  ContMDiff 𝓘(ℂ,E) (𝓘(ℂ,E).prod 𝓘(ℂ,F)) ∞ (fun x : U ↦ TotalSpace.mk' F x.val (s x))

omit [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ,E)] in
private theorem regular_iff_extend (U : Opens M) (s : ∀ x : U, V x.val) :
    Regular (E := E) (F := F) V U s ↔ ∀ x : U, ContMDiffAt 𝓘(ℂ,E) (𝓘(ℂ,E).prod 𝓘(ℂ,F)) ∞
      (fun y ↦ TotalSpace.mk' F y (extend V U s y)) x.val := by
  have he : (fun x : U ↦ TotalSpace.mk' F x.val (extend V U s x.val)) =
      (fun x : U ↦ TotalSpace.mk' F x.val (s x)) := by
    funext x
    rw [extend_apply]
  constructor
  · intro hs x
    apply contMDiffAt_subtype_iff.mp
    rw [he]
    exact hs x
  · intro hs x
    have h := contMDiffAt_subtype_iff.mpr (hs x)
    rw [he] at h
    exact h

/-- Holomorphic sections of the bundle over an open set. -/
def sectionsOn (U : Opens M) : Submodule ℂ (∀ x : U, V x.val) where
  carrier := {s | Regular (E := E) (F := F) V U s}
  zero_mem' := by
    apply (regular_iff_extend (E := E) (F := F) V U 0).mpr
    intro x
    have he : extend V U 0 = (0 : ∀ y, V y) := by
      funext y
      simp [extend]
    rw [he]
    exact (contMDiff_zeroSection ℂ V).contMDiffAt
  add_mem' := by
    intro s t hs ht
    apply (regular_iff_extend (E := E) (F := F) V U (s + t)).mpr
    intro x
    have hs' := ((regular_iff_extend (E := E) (F := F) V U s).mp hs) x
    have ht' := ((regular_iff_extend (E := E) (F := F) V U t).mp ht) x
    have he : extend V U (s + t) = extend V U s + extend V U t := by
      funext y
      by_cases hy : y ∈ U <;> simp [extend, hy]
    rw [he]
    exact hs'.add_section ht'
  smul_mem' := by
    intro c s hs
    apply (regular_iff_extend (E := E) (F := F) V U (c • s)).mpr
    intro x
    have hs' := ((regular_iff_extend (E := E) (F := F) V U s).mp hs) x
    have he : extend V U (c • s) = c • extend V U s := by
      funext y
      simp [extend]
    rw [he]
    exact hs'.const_smul_section

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℂ,E)] in
/-- A dependent section belongs to the space exactly when its total-space map is holomorphic. -/
theorem mem_sectionsOn_iff (U : Opens M) (s : ∀ x : U, V x.val) :
    s ∈ sectionsOn E F V U ↔ Regular E F V U s := Iff.rfl

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℂ,E)] in
/-- Addition of sections is pointwise. -/
@[simp] theorem sectionsOn_add_apply (U : Opens M) (s t : sectionsOn E F V U) (x : U) :
    (s + t).val x = s.val x + t.val x := rfl

variable {U W : Opens M}

/-- Restrict a holomorphic section to a smaller open set. -/
def restrictSections (h : U ≤ W) : sectionsOn (E := E) (F := F) V W →ₗ[ℂ]
    sectionsOn (E := E) (F := F) V U where
  toFun s := ⟨fun x ↦ s.val ⟨x.val, h x.property⟩, by
    change ContMDiff 𝓘(ℂ,E) (𝓘(ℂ,E).prod 𝓘(ℂ,F)) ∞
      ((fun y : W ↦ TotalSpace.mk' F y.val (s.val y)) ∘ Opens.inclusion h)
    exact s.property.comp (contMDiff_inclusion h)⟩
  map_add' := by intro s t; ext x; rfl
  map_smul' := by intro c s; ext x; rfl

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℂ,E)] in
/-- Restriction keeps the value at each point. -/
@[simp] theorem restrictSections_apply (h : U ≤ W)
    (s : sectionsOn (E := E) (F := F) V W) (x : U) :
    (restrictSections (E := E) (F := F) V h s).val x = s.val ⟨x.val, h x.property⟩ := by
  rfl

omit [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ,E)] in
private theorem regular_of_locally (s : ∀ x : U, V x.val)
    (h : ∀ x : U, ∃ (W : Opens M) (_ : x.val ∈ W) (i : W ≤ U),
      Regular (E := E) (F := F) V W (fun y ↦ s ⟨y.val, i y.property⟩)) :
    Regular (E := E) (F := F) V U s := by
  intro x
  obtain ⟨W, hx, hWU, hs⟩ := h x
  let y : W := ⟨x.val, hx⟩
  have hi := (contDiffWithinAt_localInvariantProp (I := 𝓘(ℂ,E))
    (I' := 𝓘(ℂ,E).prod 𝓘(ℂ,F)) ∞).liftPropAt_iff_comp_inclusion hWU
      (fun z : U ↦ TotalSpace.mk' F z.val (s z)) y
  exact hi.mpr (hs y)

private def extendScalar (U : Opens M) (g : HolomorphicFunction E U) : M → ℂ :=
  fun x ↦ if hx : x ∈ U then g ⟨x,hx⟩ else 0

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℂ,E)] in
/-- Multiplication by a holomorphic function preserves holomorphic sections. -/
theorem regular_smul (U : Opens M) (g : HolomorphicFunction E U)
    (s : sectionsOn (E := E) (F := F) V U) :
    Regular (E := E) (F := F) V U (fun x ↦ g x • s.val x) := by
  apply (regular_iff_extend (E := E) (F := F) V U _).mpr
  intro x
  have hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (extendScalar E U g) x.val := by
    apply contMDiffAt_subtype_iff.mp
    have he : (fun y : U ↦ extendScalar E U g y.val) = g := by
      funext y
      simp [extendScalar]
    rw [he]
    exact g.contMDiff x
  have hs := ((regular_iff_extend (E := E) (F := F) V U s.val).mp s.property) x
  have he : extend V U (fun x ↦ g x • s.val x) = extendScalar E U g • extend V U s.val := by
    funext y
    by_cases hy : y ∈ U <;> simp [extend, extendScalar, hy]
  rw [he]
  exact hg.smul_section hs

/-- Holomorphic functions act pointwise on sections. -/
instance holomorphicSMul (U : Opens M) : SMul (HolomorphicFunction E U)
    (sectionsOn (E := E) (F := F) V U) :=
  ⟨fun g s ↦ ⟨fun x ↦ g x • s.val x,
    (mem_sectionsOn_iff E F V U _).mpr (regular_smul (E := E) (F := F) V U g s)⟩⟩

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℂ,E)] in
/-- Holomorphic functions act on each fiber by their value. -/
@[simp] theorem holomorphicSMul_apply (U : Opens M) (g : HolomorphicFunction E U)
    (s : sectionsOn E F V U) (x : U) : (g • s).val x = g x • s.val x := rfl

/-- The pointwise action makes the sections a module over holomorphic functions. -/
instance holomorphicModule (U : Opens M) : Module (HolomorphicFunction E U)
    (sectionsOn (E := E) (F := F) V U) := by
  apply Module.ofMinimalAxioms
  · intro g s t; apply Subtype.ext; funext x; exact smul_add (g x) (s.val x) (t.val x)
  · intro g h s; apply Subtype.ext; funext x; exact add_smul (g x) (h x) (s.val x)
  · intro g h s; apply Subtype.ext; funext x; exact mul_smul (g x) (h x) (s.val x)
  · intro s; apply Subtype.ext; funext x; exact one_smul ℂ (s.val x)

/-- Holomorphicity of a section is local on the base. -/
private def predicate : TopCat.LocalPredicate (fun x : TopCat.of M ↦ V x) where
  pred {U} s := s ∈ sectionsOn (E := E) (F := F) V U
  res {U W} i s hs := (restrictSections (E := E) (F := F) V i.le ⟨s, hs⟩).property
  locality := by
    intro U s hs
    apply regular_of_locally (E := E) (F := F) V s
    intro x
    obtain ⟨W, hx, i, hi⟩ := hs x
    exact ⟨W, hx, i.le, hi⟩

/-- Restriction maps on holomorphic sections. -/
private def presheaf : TopCat.Presheaf (ModuleCat.{0} ℂ) (TopCat.of M) where
  obj U := ModuleCat.of ℂ (sectionsOn (E := E) (F := F) V (unop U))
  map i := ModuleCat.ofHom (restrictSections (E := E) (F := F) V i.unop.le)
  map_id := by intro U; ext s x; rfl
  map_comp := by intro U W Z i j; ext s x; rfl

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℂ,E)] in
private theorem isSheaf_presheaf : (presheaf (E := E) (F := F) V).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget _) _).mpr
  exact TopCat.subpresheafToTypes.isSheaf (predicate (E := E) (F := F) V)

/-- Holomorphic sections form a sheaf of complex vector spaces. -/
private def sheaf : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of M) :=
  ⟨presheaf (E := E) (F := F) V, isSheaf_presheaf (E := E) (F := F) V⟩

/-- The sheaf of holomorphic sections as a module over holomorphic functions. -/
def moduleSheaf : SheafOfModules.{0} (holomorphicStructureSheaf E M) :=
  modulesOfVectorSheaf _ (sheaf (E := E) (F := F) V)
    (act := fun U ↦ holomorphicModule (E := E) (F := F) V (unop U))
    (fun ⦃_ _⦄ i g s ↦ by apply Subtype.ext; rfl)

/-- Sections of the module sheaf over an open are its holomorphic sections. -/
def onOpenEquiv (U : Opens M) : HolomorphicModule.onOpen (moduleSheaf E F V) U ≃ₗ[HolomorphicFunction E U]
    sectionsOn E F V U := LinearEquiv.refl _ _

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℂ,E)] in
/-- Restriction in the module sheaf is restriction of the underlying section. -/
theorem onOpenEquiv_restrict {U W : Opens M} (h : U ≤ W)
    (s : HolomorphicModule.onOpen (moduleSheaf E F V) W) (x : U) :
    (onOpenEquiv E F V U (HolomorphicModule.restrict (moduleSheaf E F V) h s)).val x =
      (onOpenEquiv E F V W s).val ⟨x.val, h x.property⟩ := by
  rfl

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℂ,E)] in
/-- The structure sheaf acts pointwise on the values of a section. -/
theorem onOpenEquiv_smul (U : Opens M) (g : HolomorphicFunction E U)
    (s : HolomorphicModule.onOpen (moduleSheaf E F V) U) (x : U) :
    (onOpenEquiv E F V U (g • s)).val x = g x • (onOpenEquiv E F V U s).val x := by
  rfl

section Frames
variable [FiniteDimensional ℂ F]

private def frameOpen (x : M) : Opens M :=
  ⟨(trivializationAt F V x).baseSet, (trivializationAt F V x).open_baseSet⟩

private def frame (x : M) (i : Fin (Module.finrank ℂ F)) :
    sectionsOn (E := E) (F := F) V (frameOpen (F := F) V x) := by
  let e := trivializationAt F V x
  let b := Module.finBasis ℂ F
  refine ⟨fun y ↦ e.localFrame b i y.val, ?_⟩
  change ContMDiff 𝓘(ℂ,E) (𝓘(ℂ,E).prod 𝓘(ℂ,F)) ∞
    ((fun z : M ↦ TotalSpace.mk' F z (e.localFrame b i z)) ∘ Subtype.val)
  exact (e.contMDiffOn_localFrame_baseSet ∞ b i).comp_contMDiff
    contMDiff_subtypeVal (fun y ↦ y.property)

private def coefficients (x : M) {U : Opens M} (hU : U ≤ frameOpen (F := F) V x)
    (s : sectionsOn (E := E) (F := F) V U) :
    Fin (Module.finrank ℂ F) → HolomorphicFunction E U := by
  let e := trivializationAt F V x
  let b := Module.finBasis ℂ F
  intro i
  refine ⟨fun y ↦ e.localFrameCoeff 𝓘(ℂ,E) b i y.val (s.val y), ?_⟩
  intro y
  have hs := ((regular_iff_extend (E := E) (F := F) V U s.val).mp s.property) y
  have hc := contMDiffAt_localFrameCoeff (I := 𝓘(ℂ,E)) (e := e) b (hU y.property) hs i
  have he : (fun z : U ↦ e.localFrameCoeff 𝓘(ℂ,E) b i z.val (extend V U s.val z.val)) =
      (fun z : U ↦ e.localFrameCoeff 𝓘(ℂ,E) b i z.val (s.val z)) := by
    funext z
    rw [extend_apply]
  rw [← he]
  exact hc.comp y contMDiff_subtypeVal.contMDiffAt

private theorem sum_coefficients (x : M) {U : Opens M} (hU : U ≤ frameOpen (F := F) V x)
    (s : sectionsOn (E := E) (F := F) V U) :
    (∑ i, coefficients (E := E) (F := F) V x hU s i •
      restrictSections (E := E) (F := F) V hU (frame (E := E) (F := F) V x i)) = s := by
  apply Subtype.ext
  funext y
  simp only [Submodule.coe_sum, Finset.sum_apply]
  change (∑ i, coefficients (E := E) (F := F) V x hU s i y •
    (frame (E := E) (F := F) V x i).val ⟨y.val, hU y.property⟩) = s.val y
  let e := trivializationAt F V x
  let b := Module.finBasis ℂ F
  have he := e.eq_sum_localFrameCoeff_smul (I := 𝓘(ℂ,E)) (b := b)
    (s := extend V U s.val) (hU y.property)
  rw [extend_apply] at he
  change (∑ i, e.localFrameCoeff 𝓘(ℂ,E) b i y.val (s.val y) • e.localFrame b i y.val) = s.val y
  exact he.symm

private theorem sum_frame_injective (x : M) {U : Opens M} (hU : U ≤ frameOpen (F := F) V x) :
    Function.Injective (fun f : Fin (Module.finrank ℂ F) → HolomorphicFunction E U ↦
      ∑ i, f i • restrictSections (E := E) (F := F) V hU (frame (E := E) (F := F) V x i)) := by
  intro f g hfg
  funext i
  ext y
  have hp := congrFun (congrArg Subtype.val hfg) y
  simp only [Submodule.coe_sum, Finset.sum_apply] at hp
  let e := trivializationAt F V x
  let b := Module.finBasis ℂ F
  change (∑ j, f j y • e.localFrame b j y.val) = ∑ j, g j y • e.localFrame b j y.val at hp
  have hind := (e.basisAt b (hU y.property)).linearIndependent
  have hp' : (∑ j, f j y • (e.basisAt b (hU y.property)) j) =
      ∑ j, g j y • (e.basisAt b (hU y.property)) j := by
    simpa only [e.localFrame_apply_of_mem_baseSet b (hU y.property)] using hp
  have hs := hind.fintypeLinearCombination_injective (show
    Fintype.linearCombination ℂ (e.basisAt b (hU y.property)) (fun j ↦ f j y) =
      Fintype.linearCombination ℂ (e.basisAt b (hU y.property)) (fun j ↦ g j y) by
    simpa only [Fintype.linearCombination_apply] using hp')
  exact congrFun hs i

/-- Local trivializations provide local frames of the rank of the model fiber. -/
theorem hasLocalFrames : HolomorphicModule.HasLocalFrames
    (moduleSheaf (E := E) (F := F) V) (Module.finrank ℂ F) := by
  intro x
  refine ⟨frameOpen (F := F) V x, mem_baseSet_trivializationAt F V x,
    fun i ↦ frame (E := E) (F := F) V x i, ?_⟩
  apply HolomorphicModule.isFreeTuple_of_locally_bijective
  intro y hy
  refine ⟨frameOpen (F := F) V x, hy, ?_⟩
  intro U hU _
  change Function.Bijective (fun f : Fin (Module.finrank ℂ F) → HolomorphicFunction E U ↦
    ∑ i, f i • restrictSections (E := E) (F := F) V hU (frame (E := E) (F := F) V x i))
  exact ⟨sum_frame_injective (E := E) (F := F) V x hU,
    fun s ↦ ⟨coefficients (E := E) (F := F) V x hU s,
      sum_coefficients (E := E) (F := F) V x hU s⟩⟩

end Frames

/-- Sections on the whole space agree with Mathlib's holomorphic bundle sections. -/
def sectionsTopEquiv : sectionsOn E F V ⊤ ≃ₗ[ℂ] ContMDiffSection 𝓘(ℂ,E) F ∞ V where
  toFun s := ⟨fun x ↦ s.val ⟨x, trivial⟩, by
    intro x
    have hs := ((regular_iff_extend (E := E) (F := F) V ⊤ s.val).mp s.property) ⟨x, trivial⟩
    have he : extend V ⊤ s.val = fun x ↦ s.val ⟨x, trivial⟩ := by
      funext x
      simp [extend]
    rw [he] at hs
    exact hs⟩
  invFun s := ⟨fun x ↦ s x.val, by
    change ContMDiff 𝓘(ℂ,E) (𝓘(ℂ,E).prod 𝓘(ℂ,F)) ∞
      ((fun y : M ↦ TotalSpace.mk' F y (s y)) ∘ Subtype.val)
    exact s.contMDiff.comp contMDiff_subtypeVal⟩
  left_inv := by intro s; apply Subtype.ext; funext x; rfl
  right_inv := by intro s; ext x; rfl
  map_add' := by intro s t; ext x; rfl
  map_smul' := by intro c s; ext x; rfl

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℂ,E)] in
/-- The global-section comparison acts by evaluation. -/
theorem sectionsTopEquiv_apply (s : sectionsOn E F V ⊤) (x : M) :
    sectionsTopEquiv E F V s x = s.val ⟨x, trivial⟩ := by
  rfl

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℂ,E)] in
/-- The inverse global-section comparison acts by restriction to the top open. -/
theorem sectionsTopEquiv_symm_apply (s : ContMDiffSection 𝓘(ℂ,E) F ∞ V) (x : (⊤ : Opens M)) :
    ((sectionsTopEquiv E F V).symm s).val x = s x.val := by
  rfl

/-- Degree-zero sheaf cohomology is the space of global holomorphic sections. -/
def cohomologyZero : moduleCohomology (moduleSheaf E F V) 0 ≃ₗ[ℂ]
    ContMDiffSection 𝓘(ℂ,E) F ∞ V :=
  (show moduleCohomology (moduleSheaf E F V) 0 ≃ₗ[ℂ] sectionsOn E F V ⊤ from
    { toAddEquiv := moduleCohomologyZero (moduleSheaf E F V)
      map_smul' := by
        intro c x
        have h := moduleCohomologyZero_smul (moduleSheaf E F V) c x
        apply Subtype.ext
        funext y
        exact congrFun (congrArg Subtype.val h) y }).trans (sectionsTopEquiv E F V)

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℂ,E)] in
/-- The degree-zero comparison evaluates the corresponding global section. -/
theorem cohomologyZero_apply (x : moduleCohomology (moduleSheaf E F V) 0) (p : M) :
    cohomologyZero E F V x p =
      (onOpenEquiv E F V ⊤ (moduleCohomologyZero (moduleSheaf E F V) x)).val ⟨p, trivial⟩ := by
  rfl

/-- On a compact Hausdorff complex manifold, degree-zero cohomology of the
section sheaf is finite-dimensional. The model fiber is finite-dimensional. -/
theorem finiteDimensional_cohomologyZero [FiniteDimensional ℂ F]
    [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M] :
    FiniteDimensional ℂ (moduleCohomology (moduleSheaf E F V) 0) := by
  have := CompactSections.finiteDimensional_holomorphic_sections (E := E) (F := F) V
  exact Module.Finite.equiv (cohomologyZero E F V).symm

end ComplexGeometry.BundleSections
