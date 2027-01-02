import ComplexGeometry

/-! Examples of canonical powers, root covers, descent and extension. -/

open ComplexGeometry Module Set TauCeti
open scoped ContDiff Manifold

noncomputable section

namespace ComplexGeometry.Tests

section

open Function Filter
open scoped Topology TauCeti.ComplexManifold

-- A nonsmooth change of frame does not change the local index.
example (o : HomologicalOrientation (ℂ × ℂ) (ℂ × ℂ) 4) (k : ℕ) :
    o.localIndex o (⟨fun p : ℂ × ℂ ↦
        (1 + (‖p.1‖ : ℂ)) • (p.1 ^ (k + 1), p.2), by fun_prop⟩ : C(ℂ × ℂ, ℂ × ℂ)) 0 =
      ((k + 1 : ℕ) : ℤ) := by
  let A (p : ℂ × ℂ) := (1 + (‖p.1‖ : ℂ)) • ContinuousLinearMap.id ℂ (ℂ × ℂ)
  refine SurfaceIndex.localIndex o (by simp [finrank_prod]) (A := A)
    (u := id) (g := id ^ (k + 1)) (by unfold A; fun_prop) ?_ analyticAt_id rfl ?_
    (analyticAt_id.pow _) (by simp) ?_ (.of_forall fun _ ↦ rfl)
  · simpa [A] using (bijective_id : Bijective (id : ℂ × ℂ → ℂ × ℂ))
  · simpa using (bijective_id : Bijective (id : ℂ × ℂ → ℂ × ℂ))
  · rw [analyticOrderAt_pow analyticAt_id, analyticOrderAt_id]
    simp

-- Interchanging the two complex coordinates preserves the sign.
example (o : HomologicalOrientation (ℂ × ℂ) (ℂ × ℂ) 4) :
    o.localIndex o (⟨fun p : ℂ × ℂ ↦ (p.2 ^ 2, p.1), by fun_prop⟩ : C(ℂ × ℂ, ℂ × ℂ)) 0 =
      2 := by
  let u := ContinuousLinearEquiv.prodComm ℂ ℂ ℂ
  have h := SurfaceIndex.localIndex_fixed o (by simp [finrank_prod])
    (A := ContinuousLinearMap.id ℂ (ℂ × ℂ)) (u := u) (g := id ^ 2) (m := 2)
    (f := (⟨fun p : ℂ × ℂ ↦ (p.2 ^ 2, p.1), by fun_prop⟩ : C(ℂ × ℂ, ℂ × ℂ)))
    injective_id (u.toContinuousLinearMap.analyticAt 0) (map_zero u)
    (by rw [u.hasFDerivAt.fderiv]; exact u.bijective) (analyticAt_id.pow _) (by simp)
    (by rw [analyticOrderAt_pow analyticAt_id, analyticOrderAt_id]; simp)
    (.of_forall fun _ ↦ rfl)
  simpa using h

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [CompactSpace X] (d : finrank ℂ E = 2) {V : ∀ x : X, TangentSpace 𝓘(ℂ, E) x}
  (hv : Continuous fun x ↦ Bundle.TotalSpace.mk' E x (V x))

include d hv

example (hf : {x | V x = 0}.Finite) (m : X → ℕ)
    (hm : ∀ x, V x = 0 → SurfaceZero V x (m x)) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
    eulerChar X = ∑ x ∈ hf.toFinset, (m x : ℤ) :=
  SurfaceZero.eulerChar_eq_sum d hv hf m hm

example (hn : ∀ x, V x ≠ 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
    eulerChar X = 0 := by
  have hf : {x | V x = 0}.Finite := Set.finite_empty.subset (fun x hx ↦ (hn x hx).elim)
  simpa using SurfaceZero.eulerChar_eq_sum d hv hf (fun _ ↦ 0) (fun x hx ↦ (hn x hx).elim)

end

abbrev C2 := EuclideanSpace ℂ (Fin 2)
abbrev C3 := ℂ × (Fin 2 → ℂ)

-- The canonical bundle of the punctured line is trivial, yet the frame z
-- of its nth power produces a connected cover of degree n.
namespace PuncturedLine

open TopologicalSpace

def base : Opens ℂ := ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩

instance : ConnectedSpace base :=
  isConnected_iff_connectedSpace.mp
    (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ))

theorem order_one : canonicalOrder ℂ base = 1 :=
  (canonicalOrder_eq_one_iff ℂ base).mpr (mem_trivialDegrees_iff.mpr
    ⟨fun _ ↦ 1, mem_canonicalPower_modelOpen_iff.mpr contMDiff_const, fun _ ↦ one_ne_zero⟩)

def frame (n : ℕ) : canonicalPower ℂ base n :=
  ⟨Subtype.val, mem_canonicalPower_modelOpen_iff.mpr contMDiff_subtypeVal⟩

theorem frame_ne_zero (n : ℕ) (x : base) : (frame n).val x ≠ 0 := x.2

abbrev Roots (n : ℕ) (hn : 0 < n) := CanonicalRoot (frame n) hn (frame_ne_zero n)

variable {n : ℕ} (hn : 0 < n)

def param (z : base) : Roots n hn :=
  ⟨⟨z.val ^ n, pow_ne_zero n (frame_ne_zero n z)⟩, z.val, rfl⟩

theorem connected : ConnectedSpace (Roots n hn) := by
  have hs : Function.Surjective (param hn) := by
    intro r
    exact ⟨⟨r.value, r.value_ne_zero⟩, CanonicalRoot.ext (Subtype.ext r.equation) rfl⟩
  apply hs.connectedSpace
  apply continuous_iff_continuousAt.mpr
  intro z
  apply (CanonicalRoot.continuousAt_iff (mem_chart_source ℂ (param hn z).base)).mpr
  refine ⟨((continuous_subtypeVal.pow n).subtype_mk _).continuousAt, ?_⟩
  have he : CanonicalRoot.coord (param hn z).base ∘ param hn = (Subtype.val : base → ℂ) := by
    funext t
    simp [Function.comp_apply, CanonicalRoot.coord, transition_modelOpen, param]
  rw [he]
  exact continuous_subtypeVal.continuousAt

private theorem full_degree_of_connected {s : canonicalPower ℂ base n}
    {hs : ∀ x, s.val x ≠ 0} (a : CanonicalRoot s hn hs) [ConnectedSpace (CanonicalRoot s hn hs)] :
    Nat.card a.componentGroup = n := by
  let : NeZero n := ⟨hn.ne'⟩
  have htop : a.componentGroup = ⊤ := by
    apply (Subgroup.eq_top_iff' _).mpr
    intro g
    exact (mem_componentStabilizer_iff (⟨a, mem_connectedComponent⟩ : connectedComponent a) g).mpr
      (isPreconnected_univ.subset_connectedComponent (mem_univ a) (mem_univ _))
  rw [htop]
  exact (Nat.card_congr Subgroup.topEquiv.toEquiv).trans (Complex.card_rootsOfUnity n)

theorem component_degree (a : Roots n hn) : Nat.card a.componentGroup = n := by
  let := connected hn
  exact full_degree_of_connected hn a

example : canonicalOrder ℂ base = 1 ∧
    ∃ a : Roots 12 (by decide), Nat.card a.componentGroup = 12 :=
  ⟨order_one, param (by decide) ⟨1, one_ne_zero⟩, component_degree _ _⟩

def constantFrame (n : ℕ) : canonicalPower ℂ base n :=
  ⟨fun _ ↦ 1, mem_canonicalPower_modelOpen_iff.mpr contMDiff_const⟩

theorem constantFrame_ne_zero (n : ℕ) (x : base) : (constantFrame n).val x ≠ 0 := one_ne_zero

abbrev ConstantRoots (n : ℕ) (hn : 0 < n) :=
  CanonicalRoot (constantFrame n) hn (constantFrame_ne_zero n)

theorem constant_degree (a : ConstantRoots n hn) : Nat.card a.componentGroup = 1 := by
  apply Nat.eq_one_of_dvd_one
  exact (a.card_componentGroup_dvd_iff_frame_power (d := 1) (k := n) (one_mul n).symm).mpr
    ⟨constantFrame 1, constantFrame_ne_zero 1, fun _ ↦ one_pow n⟩

example : ¬ ConnectedSpace (ConstantRoots 2 (by decide)) := by
  intro h
  obtain ⟨a⟩ := h.toNonempty
  have he := (full_degree_of_connected _ a).symm.trans (constant_degree _ a)
  contradiction

example : ConnectedSpace (Roots 2 (by decide)) := connected _

-- The unit coefficient in position 1 on any open must recover the root coordinate.
example (a : Roots 12 (by decide)) (U : Opens base) :
    ∃ s : (i : Fin (Nat.card a.componentGroup)) → canonicalPower ℂ U (-(i.val : ℤ)),
      ∀ x : a.componentPreimage U, ((a.componentDecompositionOn U).symm s).val x = x.val.val.value := by
  let j : Fin (Nat.card a.componentGroup) := ⟨1, by rw [component_degree]; decide⟩
  let c (i : Fin (Nat.card a.componentGroup)) : canonicalPower ℂ base (-(i.val : ℤ)) :=
    ⟨fun _ ↦ 1, mem_canonicalPower_modelOpen_iff.mpr contMDiff_const⟩
  refine ⟨fun i ↦ if i = j then canonicalPowerToOpen U _ (c i) else 0, fun x ↦ ?_⟩
  rw [CanonicalRoot.componentDecompositionOn_symm_apply, Finset.sum_eq_single j]
  · simp [c, j]
  · intro i _ hij
    simp [hij]
  · simp

example (a : Roots 12 (by decide)) (U V : Opens base) (h : V ≤ U)
    (f : canonicalPower ℂ (a.componentPreimage U) 0) (i : Fin (Nat.card a.componentGroup)) :
    a.componentDecompositionOn V (canonicalPowerRestrict (a.componentPreimage_mono h) 0 f) i =
      canonicalPowerRestrict h (-(i.val : ℤ)) (a.componentDecompositionOn U f i) :=
  a.componentDecompositionOn_restrict h f i

-- Test the comparison with the categorical product on sections of every open.
open CategoryTheory CategoryTheory.Limits Opposite in
example (a : Roots 12 (by decide)) (U : Opens base)
    (s : (i : Fin (Nat.card a.componentGroup)) → canonicalPower ℂ U (-(i.val : ℤ)))
    (i : Fin (Nat.card a.componentGroup)) :
    (((a.componentDirectImageIso.hom ≫ Pi.π (fun j : Fin (Nat.card a.componentGroup) ↦
      canonicalPowerSheaf ℂ base (-(j.val : ℤ))) i).hom.app (op U))
      ((a.componentDecompositionOn U).symm s)) = s i := by
  rw [CanonicalRoot.componentDirectImageIso_hom_π_app, LinearEquiv.apply_symm_apply]

-- In a frame varying by z, the constant section has coefficient 1/z.
def reciprocal : HolomorphicFunction ℂ base :=
  (powerFrameEquiv (frame 12) (frame_ne_zero 12)).symm (constantFrame 12)

theorem reciprocal_apply (x : base) : reciprocal x = (x.val)⁻¹ := by
  rw [reciprocal, powerFrameEquiv_symm_apply]
  exact one_div _

example : IsUnit reciprocal :=
  (powerFrameEquiv_isUnit_iff (frame 12) (frame_ne_zero 12) _).mpr (constantFrame_ne_zero 12)

-- The coefficient is defined on an open. Global extension to the ambient line fails.
example : ¬ ∃ g : HolomorphicFunction ℂ ℂ, ∀ x : base, g x.val = reciprocal x := by
  rintro ⟨g, h⟩
  have he : Set.EqOn (fun z : ℂ ↦ z * g z) (fun _ ↦ 1) {0}ᶜ := by
    intro z hz
    have h' : g z = z⁻¹ := (h ⟨z, hz⟩).trans (reciprocal_apply _)
    change z * g z = 1
    rw [h', mul_inv_cancel₀ (show z ≠ 0 from hz)]
  have h0 := he.closure (continuous_id.mul g.contMDiff.continuous) continuous_const
    (dense_compl_singleton (0 : ℂ) (0 : ℂ))
  exact zero_ne_one ((zero_mul (g 0)).symm.trans h0)

-- Evaluate the inverse of the module trivialization over a smaller open.
open CategoryTheory Opposite in
example {V : Opens ℂ} (h : V ≤ base) (x : V) :
    (show HolomorphicFunction ℂ V from
      (canonicalPowerOverIso (frame 12) (frame_ne_zero 12)).inv.val.app
        (op (Over.mk (homOfLE h))) (canonicalPowerRestrict h _ (constantFrame 12))) x =
        (x.val)⁻¹ := by
  rw [canonicalPowerOverIso_inv_app]
  exact one_div _

example : (canonicalPowerModule ℂ base (-12)).IsLocallyFree := inferInstance

example : (canonicalPowerModule ℂ base (-12)).IsFiniteType := inferInstance

example : (canonicalPowerModule ℂ base (-12)).IsQuasicoherent := inferInstance

section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

-- Project the reconstructed function in the category of modules on the base.
example (a : Roots 12 (by decide)) (U : Opens base)
    (s : (i : Fin (Nat.card a.componentGroup)) → canonicalPower ℂ U (-(i.val : ℤ)))
    (i : Fin (Nat.card a.componentGroup)) :
    ((a.componentDirectImageModuleIso.hom ≫
      biproduct.π (fun j : Fin (Nat.card a.componentGroup) ↦
        canonicalPowerModule ℂ base (-(j.val : ℤ))) i).val.app (op U))
        (canonicalPowerZeroEquiv ℂ (a.componentPreimage U)
          ((a.componentDecompositionOn U).symm s)) = s i := by
  refine (a.componentDirectImageModuleIso_hom_π_app U i
    (canonicalPowerZeroEquiv ℂ (a.componentPreimage U)
      ((a.componentDecompositionOn U).symm s))).trans ?_
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

end

-- A global frame can have a discontinuous stored value. It has regular
-- coefficients in either fixed trivialization of this atlas.
namespace MovingFrame

open Classical in
def pick (x : base) : Bool := if x.val = 2 then true else false

def scale (i : Bool) (x : base) : ℂ := if i then x.val else 1

theorem regular (i : Bool) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (scale i) := by
  cases i
  · exact contMDiff_const
  · exact contMDiff_subtypeVal

theorem unit (i : Bool) (x : base) : scale i x ≠ 0 := by
  cases i
  · exact one_ne_zero
  · exact x.2

def L : LineCocycle ℂ base Bool where
  domain _ := ⊤
  indexAt := pick
  mem_domain _ := Opens.mem_top _
  factor i j x := scale i x / scale j x
  regular i j := ((regular i).div₀ (regular j) (unit j)).contMDiffOn
  self i x _ := div_self (unit i x)
  comp i j k x _ _ _ := by field_simp [unit]

def value (x : base) := (scale (pick x) x)⁻¹

theorem fixed (i : Bool) : L.coeff value i = fun x ↦ (scale i x)⁻¹ := by
  funext x
  change scale (pick x) x / scale i x * (scale (pick x) x)⁻¹ = _
  field_simp [unit]

def t : L.sections := ⟨value, by
  rw [L.mem_sections_iff]
  intro i
  rw [fixed]
  exact ((regular i).inv₀ (unit i)).contMDiffOn⟩

theorem not_continuous_value : ¬ Continuous t.val := by
  let z : base := ⟨2, two_ne_zero⟩
  intro h
  have he : Set.EqOn t.val (fun _ ↦ 1) {z}ᶜ := by
    intro x hx
    have hx' : x.val ≠ 2 := fun h ↦ hx (Subtype.ext h)
    simp [t, value, scale, pick, hx']
  have hd : Dense ((Subtype.val : base → ℂ) ⁻¹' {(2 : ℂ)}ᶜ) :=
    (dense_compl_singleton (2 : ℂ)).preimage base.isOpen.isOpenMap_subtypeVal
  have hd' : Dense ({z}ᶜ : Set base) := by
    refine hd.mono ?_
    intro x hx h'
    exact hx (congrArg Subtype.val (show x = z from h'))
  have h₂ := he.closure h continuous_const (hd' z)
  norm_num [t, value, pick, scale, z] at h₂

-- The preferred-coordinate identity is not a holomorphic map to the
-- constant presentation. It would turn the same value into a function.
example : (fun _ ↦ (1 : ℂ)) ∉ (L.homLine (LineCocycle.trivial ℂ base)).sections := by
  intro h
  have h' := L.hom_mul_mem _ h t.property
  apply not_continuous_value
  have hh := LineCocycle.mem_trivial_sections_iff.mp h'
  simpa only [one_mul] using hh.continuous

example : L.moduleSheaf.IsLocallyFree := inferInstance

-- Use the moving frames on the cover of degree twelve. Synthesis of
-- the coefficient in position one must recover multiplication by the root.
example (a : Roots 12 (by decide)) :
    ∃ s : (i : Fin (Nat.card a.componentGroup)) → (L.twist (-(i.val : ℤ))).sections,
      ∀ x : a.component, ((a.componentTwistedDecomposition L).symm s).val x =
        value (a.componentBase x) * x.val.value := by
  let j : Fin (Nat.card a.componentGroup) := ⟨1, by rw [component_degree]; decide⟩
  let c (i : Fin (Nat.card a.componentGroup)) : canonicalPower ℂ base (-(i.val : ℤ)) :=
    ⟨fun _ ↦ 1, mem_canonicalPower_modelOpen_iff.mpr contMDiff_const⟩
  let v (i : Fin (Nat.card a.componentGroup)) : (L.twist (-(i.val : ℤ))).sections :=
    L.tensorSections _ t (c i)
  refine ⟨fun i ↦ if i = j then v i else 0, ?_⟩
  intro x
  rw [a.componentTwistedDecomposition_symm_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte]
    change value (a.componentBase x) * 1 * x.val.value ^ 1 = _
    rw [mul_one, pow_one]
  · intro i _ hij
    simp [hij]
  · simp

example (a : Roots 12 (by decide)) (x : a.component)
    (s : (L.pullback a.isLocalDiffeomorph_componentBase.contMDiff).sections)
    (i : Fin (Nat.card a.componentGroup)) :
    (a.componentTwistedDecomposition L s i).val (a.componentBase x) =
      characterExpansion a.componentCharacter_injective (fun g ↦ s.val (g • x)) i *
        x.val.value ^ (-(i.val : ℤ)) :=
  a.componentTwistedDecomposition_apply L s i x

-- Recover a Mathlib bundle of negative canonical degree as a presentation.
example : Nonempty (canonicalPower ℂ base (-12) ≃ₗ[ℂ]
    (LineCocycle.ofBundle ℂ (powerBundleCore ℂ base (-12)).Fiber).sections) :=
  ⟨(powerSectionsEquiv ℂ base (-12)).trans
    (LineCocycle.ofBundleSectionsEquiv ℂ (powerBundleCore ℂ base (-12)).Fiber)⟩

-- Change presentation by a multiplier whose stored scalar is discontinuous.
def frameIso : (LineCocycle.trivial ℂ base).Iso L where
  hom := ⟨value, L.mem_hom_trivial_iff.mpr t.property⟩
  ne_zero x := inv_ne_zero (unit (pick x) x)

example : L.picardClass = 1 :=
  frameIso.symm.picardClass_eq.trans (LineCocycle.picardClass_trivial ℂ base)

example : (L.power (-12)).IsTrivial :=
  LineCocycle.isTrivial_power (L.isTrivial_iff_iso.mpr ⟨frameIso⟩) _

example (x : base) :
    (LineCocycle.isoOfModuleIso frameIso.moduleIso).hom.val x = value x := by
  have h := (LineCocycle.isoEquivModuleIso _ _).symm_apply_apply frameIso
  change LineCocycle.isoOfModuleIso frameIso.moduleIso = frameIso at h
  rw [h]
  rfl

example : LineCocycle.moduleScalar frameIso.moduleIso.inv = fun x ↦ scale (pick x) x := by
  change LineCocycle.moduleScalar frameIso.symm.hom.moduleMap = _
  rw [LineCocycle.moduleScalar_moduleMap]
  funext x
  rw [LineCocycle.Iso.symm_hom_apply]
  exact inv_inv _

-- A holomorphic section of the root covering can have discontinuous
-- preferred scalar. Its square is taken in the line bundle, pointwise.
def squared : (L.power (↑(2 : ℕ))).sections := ⟨t.val ^ 2, L.pow_mem_power t.property 2⟩

theorem squared_ne_zero (x : base) : squared.val x ≠ 0 :=
  pow_ne_zero _ (frameIso.ne_zero x)

abbrev Double := L.Root (n := 2) squared (by decide) squared_ne_zero

def branch : base → Double := fun x ↦ ⟨x, t.val x, rfl⟩

theorem holomorphic_branch : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ branch := by
  have hi := contMDiff_id (I := 𝓘(ℂ)) (M := ↥base) (n := ∞)
  exact LineCocycle.Root.contMDiff_lift (s := squared) (hn := by decide)
    (hs := squared_ne_zero) hi (L.pullbackSections hi t) (fun _ ↦ rfl)

example : ¬ Continuous (LineCocycle.Root.value ∘ branch) := not_continuous_value

example : ¬ ConnectedSpace Double := by
  intro hc
  let z : base := ⟨1, one_ne_zero⟩
  let p : Double → base := LineCocycle.Root.base
  have hp : IsCoveringMap p := LineCocycle.Root.isCoveringMap_base
  have he : branch ∘ p = id := hp.eq_of_comp_eq
    (holomorphic_branch.continuous.comp hp.continuous) continuous_id rfl (branch z) rfl
  let r : Double := ⟨z, -t.val z, by rw [neg_sq]; rfl⟩
  have hv : t.val z = -t.val z := congrArg LineCocycle.Root.value (congrFun he r)
  norm_num [z, t, value, pick, scale] at hv

-- Evaluation in degree zero respects actual sections in a moving frame.
example : ¬ Continuous (L.cohomologyZero (L.cohomologyZero.symm t)).val := by
  rw [LinearEquiv.apply_symm_apply]
  exact not_continuous_value

-- Compute a degree-zero projection by the character expansion in the root.
example (a : Roots 12 (by decide)) (x : a.component)
    (s : (L.pullback a.isLocalDiffeomorph_componentBase.contMDiff).sections)
    (i : Fin (Nat.card a.componentGroup)) :
    ((L.twist (-(i.val : ℤ))).cohomologyZero
        (a.componentTwistedCohomology L 0
          ((L.pullback a.isLocalDiffeomorph_componentBase.contMDiff).cohomologyZero.symm s)
          i)).val (a.componentBase x) =
      characterExpansion a.componentCharacter_injective (fun g ↦ s.val (g • x)) i *
        x.val.value ^ (-(i.val : ℤ)) := by
  rw [CanonicalRoot.componentTwistedCohomology_zero, LinearEquiv.apply_symm_apply]
  exact a.componentTwistedDecomposition_apply L s i x

-- A single specified summand can be recovered even in positive cohomological degree.
example (a : Roots 12 (by decide)) (q : ℕ)
    (i : Fin (Nat.card a.componentGroup)) (x : (L.twist (-(i.val : ℤ))).cohomology q) :
    ∃ y, a.componentTwistedCohomology L q y i = x := by
  classical
  refine ⟨(a.componentTwistedCohomology L q).symm (Pi.single i x), ?_⟩
  rw [LinearEquiv.apply_symm_apply, Pi.single_eq_same]

-- The constant frame gives only one summand, even for exponent twelve.
example (a : ConstantRoots 12 (by decide)) :
    Nat.card a.componentGroup = 1 ∧
    Nonempty (moduleCohomology (.unit (holomorphicStructureSheaf ℂ a.component)) 1 ≃ₗ[ℂ]
      ((i : Fin (Nat.card a.componentGroup)) →
        moduleCohomology (canonicalPowerModule ℂ base (-(i.val : ℤ))) 1)) :=
  ⟨constant_degree _ a, ⟨a.componentCohomology 1⟩⟩

-- A discontinuous preferred coefficient still gives the zero divisor.
example : ∃ h : t ≠ 0, L.zeroDivisor t h = 0 := by
  have ht (x : base) : t.val x ≠ 0 := inv_ne_zero (unit _ _)
  have hn : t ≠ 0 := fun he ↦ ht (Classical.arbitrary base) (by rw [he]; rfl)
  refine ⟨hn, ?_⟩
  ext x
  rw [L.zeroDivisor_apply, (L.vanishingOrder_eq_zero t).mpr (ht x)]
  rfl

end MovingFrame

-- The canonical pullback class is intrinsic for a local biholomorphism.
example (a : Roots 12 (by decide)) :
    PicardGroup.pullback a.isLocalDiffeomorph_componentBase.contMDiff
      (canonicalLine ℂ base).picardClass =
      (canonicalLine ℂ a.component).picardClass := by
  rw [PicardGroup.pullback_picardClass]
  exact (jacobianIso a.isLocalDiffeomorph_componentBase).picardClass_eq

example (a : Roots 12 (by decide)) (s : canonicalPower ℂ base (-12)) :
    ((jacobianPowerIso a.isLocalDiffeomorph_componentBase (-12)).sectionsEquiv
      (((canonicalLine ℂ base).power (-12)).pullbackSections
        a.isLocalDiffeomorph_componentBase.contMDiff s)).val =
        s.val ∘ a.componentBase := by
  rw [jacobianPowerIso_pullbackSections, CanonicalRoot.powerPullback_componentBase]

-- Use the general line-bundle covering with a nonconstant frame.
example : ConnectedSpace ((canonicalLine ℂ base).Root (CanonicalRoot.asLineFrame (frame 12))
    (by decide) (fun x ↦ frame_ne_zero 12 x)) :=
  (CanonicalRoot.lineRootEquiv (frame 12) (by decide) (frame_ne_zero 12)).toHomeomorph.connectedSpace_iff.mp
    (connected _)

example (a : Roots 12 (by decide)) : Nat.card a.linePoint.componentGroup = 12 := by
  rw [a.componentGroup_linePoint]
  exact component_degree _ a

-- A whole component of the target can have empty inverse image.
example (q : ℕ) :
    Nonempty (moduleCohomology (.unit (holomorphicStructureSheaf ℂ (⊥ : Opens ℂ))) q ≃ₗ[ℂ]
      moduleCohomology (holomorphicDirectImage
        (contMDiff_subtypeVal (U := (⊥ : Opens ℂ)) (I := 𝓘(ℂ)) (n := ∞))) q) := by
  have hc : IsClosedMap (Subtype.val : (⊥ : Opens ℂ) → ℂ) := by
    intro S _
    rw [show S = ∅ from Set.eq_empty_of_forall_notMem (fun x _ ↦ x.property), Set.image_empty]
    exact isClosed_empty
  refine ⟨finiteDirectImageEquiv _ hc ?_ _ q⟩
  intro y
  exact Set.finite_empty.subset (fun x _ ↦ (show False from x.property).elim)

end PuncturedLine


-- The determinant is a holomorphic bundle map even at a branch point.
example : (jacobianHom (E := ℂ) (f := fun z : ℂ ↦ z ^ 2)
    (contDiff_id.pow 2).contMDiff).val 0 = 0 := by
  change jacobian (fun z : ℂ ↦ z ^ 2) 0 = 0
  have hh : HasDerivAt (fun z : ℂ ↦ z ^ 2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℂ)
  rw [jacobian, hh.hasFDerivAt.fderiv]
  simp [ContinuousLinearMap.det]

-- No compactness of the parameter space is supplied.
namespace ProductProjection

abbrev Plane := ℂ × ℂ

def frame (n : ℕ) : canonicalPower Plane Plane n :=
  ⟨fun _ ↦ 1, mem_canonicalPower_model_iff.mpr contDiff_const⟩

theorem frame_ne_zero (n : ℕ) (x : Plane) : (frame n).val x ≠ 0 := one_ne_zero

abbrev Roots (n : ℕ) (hn : 0 < n) := CanonicalRoot (frame n) hn (frame_ne_zero n)

def parameter (p : Plane) : (univ : Set ℂ) := ⟨p.2, mem_univ _⟩

example (a : Roots 12 (by decide)) (c : (univ : Set ℂ)) :
    IsConnected ((parameter ∘ a.componentBase) ⁻¹' {c}) :=
  isConnected_fiber_of_covering_of_product a.isCoveringMap_componentBase convex_univ
    ((Homeomorph.refl ℂ).prodCongr (Homeomorph.Set.univ ℂ).symm) (fun _ ↦ rfl) c

-- The base and source of an ordinary pullback need not have equal dimension.
example (c : ℂ) (L : LineCocycle Plane Plane Bool) (s : L.sections) (z : ℂ) :
    ∃ hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ, Plane) ∞ (fun x : ℂ ↦ (x, c)),
      (L.pullbackSections hf s).val z = s.val (z, c) :=
  ⟨(contDiff_id.prodMk contDiff_const).contMDiff, rfl⟩

-- The chosen coordinate on the base enters the adjunction scalar.
abbrev incl (c : ℂ) (x : ℂ) : Plane := (x, c)

theorem incl_holo (c : ℂ) : ContMDiff 𝓘(ℂ) 𝓘(ℂ, Plane) ∞ (incl c) :=
  (contDiff_id.prodMk contDiff_const).contMDiff

theorem proj_holo : ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ) ∞ (Prod.snd : Plane → ℂ) := contDiff_snd.contMDiff

theorem incl_deriv (c x : ℂ) :
    modelDifferential ℂ Plane (incl c) x = LinearMap.inl ℂ ℂ ℂ := by
  unfold modelDifferential incl
  rw [mfderiv_eq_fderiv, (hasFDerivAt_prodMk_left (𝕜 := ℂ) x c).fderiv]
  rfl

theorem proj_deriv (x : Plane) :
    modelDifferential Plane ℂ Prod.snd x = LinearMap.snd ℂ ℂ ℂ := by
  unfold modelDifferential
  rw [mfderiv_eq_fderiv, fderiv_snd]
  rfl

theorem incl_inj (c x : ℂ) : Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, Plane) (incl c) x) := by
  change Function.Injective (modelDifferential ℂ Plane (incl c) x)
  rw [incl_deriv]
  exact fun _ _ h ↦ congrArg Prod.fst h

theorem proj_surj (x : Plane) : Function.Surjective (mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ) Prod.snd x) := by
  change Function.Surjective (modelDifferential Plane ℂ Prod.snd x)
  rw [proj_deriv]
  exact fun t ↦ ⟨(0, t), rfl⟩

theorem slice_det (c x : ℂ) :
    fiberJacobian (LinearEquiv.refl ℂ Plane) (incl c) Prod.snd x = 1 := by
  rw [fiberJacobian_eq_of_lift _ (incl_holo c) proj_holo (b := c) (fun _ ↦ rfl)
    (incl_inj c) (fun _ ↦ proj_surj _) x (w := LinearMap.inr ℂ ℂ ℂ) (by rw [proj_deriv]; rfl),
    incl_deriv]
  have hi : (LinearEquiv.refl ℂ Plane).toLinearMap.comp
      ((LinearMap.inl ℂ ℂ ℂ).coprod (LinearMap.inr ℂ ℂ ℂ)) = LinearMap.id := by
    ext <;> simp
  rw [hi, LinearMap.det_id]

example (m : ℤ) (s : canonicalPower Plane Plane m) (c x : ℂ) :
    (restrictToFiber (LinearEquiv.refl ℂ Plane) (incl_holo c) proj_holo (b := c)
      (fun _ ↦ rfl) (incl_inj c) (fun _ ↦ proj_surj _) m s).val x = s.val (x, c) := by
  rw [restrictToFiber_apply, slice_det, one_zpow, one_mul]

abbrev doubleProj : Plane →L[ℂ] ℂ := (2 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ

theorem double_deriv (x : Plane) :
    modelDifferential Plane ℂ doubleProj x = (2 : ℂ) • LinearMap.snd ℂ ℂ ℂ := by
  unfold modelDifferential
  rw [mfderiv_eq_fderiv, doubleProj.hasFDerivAt.fderiv]
  rfl

theorem double_surj (x : Plane) :
    Function.Surjective (mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ) doubleProj x) := by
  change Function.Surjective (modelDifferential Plane ℂ doubleProj x)
  rw [double_deriv]
  intro t
  exact ⟨(0, t / 2), by simp [mul_div_cancel₀]⟩

example (c x : ℂ) :
    fiberJacobian (LinearEquiv.refl ℂ Plane) (incl c) doubleProj x = (2 : ℂ)⁻¹ := by
  let w := (2 : ℂ)⁻¹ • LinearMap.inr ℂ ℂ ℂ
  have hw : (modelDifferential Plane ℂ doubleProj (incl c x)).comp w = LinearMap.id := by
    rw [double_deriv]
    apply LinearMap.ext
    intro t
    simp [w]
  rw [fiberJacobian_eq_of_lift _ (incl_holo c) doubleProj.contDiff.contMDiff
    (b := 2 * c) (fun _ ↦ rfl) (incl_inj c) (fun _ ↦ double_surj _) x hw, incl_deriv]
  have hi : (LinearEquiv.refl ℂ Plane).toLinearMap.comp
      ((LinearMap.inl ℂ ℂ ℂ).coprod w) =
      (LinearMap.id : ℂ →ₗ[ℂ] ℂ).prodMap ((2 : ℂ)⁻¹ • LinearMap.id) := by
    apply LinearMap.ext
    intro ⟨z,t⟩
    simp [w]
  rw [hi, LinearMap.det_prodMap, LinearMap.det_smul]
  simp

-- The component was chosen on the whole plane before selecting the fiber.
abbrev sliceRoots (c : ℂ) :=
  CanonicalRoot.FiberRoot (LinearEquiv.refl ℂ Plane) (incl_holo c) proj_holo (b := c)
    (fun _ ↦ rfl) (incl_inj c) (fun _ ↦ proj_surj _) (frame 12) (by decide) (frame_ne_zero 12)

example (a : Roots 12 (by decide)) (c : ℂ) :
    ∃ z : sliceRoots c, z.componentGroup = a.componentGroup ∧
      Nonempty (z.component ≃ₜ ↥(a.componentBase ⁻¹' range (incl c))) := by
  have hcon : IsPreconnected (a.componentBase ⁻¹' range (incl c)) := by
    have ht : IsConnected ((parameter ∘ a.componentBase) ⁻¹' {⟨c, mem_univ _⟩}) :=
      isConnected_fiber_of_covering_of_product a.isCoveringMap_componentBase convex_univ
        ((Homeomorph.refl ℂ).prodCongr (Homeomorph.Set.univ ℂ).symm) (fun _ ↦ rfl) _
    have hr : range (incl c) = parameter ⁻¹' {⟨c, mem_univ _⟩} := by
      ext x
      exact ⟨by rintro ⟨y, rfl⟩; exact rfl,
        fun h ↦ ⟨x.1, Prod.ext rfl (congrArg Subtype.val
          (show parameter x = ⟨c, mem_univ _⟩ from h)).symm⟩⟩
    rw [hr]
    exact ht.isPreconnected
  obtain ⟨z, hz, _⟩ := CanonicalRoot.exists_fromFiber_mem_component (LinearEquiv.refl ℂ Plane)
    (incl_holo c) proj_holo (b := c) (fun _ ↦ rfl) (incl_inj c) (fun _ ↦ proj_surj _) a 0
  have he : Topology.IsEmbedding (incl c) := isEmbedding_prodMkLeft _
  exact ⟨z, CanonicalRoot.componentGroup_fromFiber _ _ _ _ _ _ a z he hz hcon,
    ⟨CanonicalRoot.fiberComponentHomeomorph _ _ _ _ _ _ a z he hz hcon⟩⟩

end ProductProjection

namespace BranchedProjection

def square (z : ℂ) : ℂ := z ^ 2

theorem holo : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ square :=
  (contDiff_id.pow 2).contMDiff

theorem proper : IsProperMap square := by
  refine isProperMap_iff_tendsto_cocompact.mpr ⟨holo.continuous, ?_⟩
  rw [← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]
  simpa [square, pow_two, norm_mul] using
    (tendsto_norm_cobounded_atTop (E := ℂ)).atTop_mul_atTop₀ tendsto_norm_cobounded_atTop

def split : ℂ ≃ₗ[ℂ] (Fin 0 → ℂ) × ℂ :=
  LinearEquiv.ofFinrankEq _ _ (by simp)

theorem derivative (z v : ℂ) : modelDifferential ℂ ℂ square z v = (v * (2 * z) : ℂ) := by
  unfold modelDifferential square
  rw [mfderiv_eq_fderiv, (hasDerivAt_pow 2 z).hasFDerivAt.fderiv]
  change v * ((2 : ℕ) * z ^ (2 - 1)) = _
  norm_num

-- The local submersion family excludes the ramification value.
example (c : ℂ) : c ∈ regularValueOpen split holo proper ↔ c ≠ 0 := by
  rw [mem_regularValueOpen]
  change (∀ z, square z = c → Function.Surjective (modelDifferential ℂ ℂ square z)) ↔ _
  constructor
  · intro h hc
    obtain ⟨v, hv⟩ := h 0 (by simp [square, hc]) 1
    simp [derivative] at hv
  · intro hc z hz w
    have h : z ≠ 0 := by rintro rfl; exact hc (by simp [← hz, square])
    refine ⟨w / (2 * z), ?_⟩
    rw [derivative, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero h)]

-- The finite direct image comparison includes the branch value.
theorem finite_square (y : ℂ) : (square ⁻¹' {y}).Finite := by
  rcases (square ⁻¹' {y}).eq_empty_or_nonempty with h | ⟨w, hw⟩
  · rw [h]
    exact Set.finite_empty
  refine ((Set.finite_singleton w).insert (-w)).subset ?_
  intro z hz
  have h : z ^ 2 = w ^ 2 := (show square z = y from hz).trans (Eq.symm hw)
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).symm

example (q : ℕ) :
    Nonempty (moduleCohomology (.unit (holomorphicStructureSheaf ℂ ℂ)) q ≃ₗ[ℂ]
      moduleCohomology (holomorphicDirectImage holo) q) :=
  ⟨finiteDirectImageEquiv holo proper.isClosedMap finite_square _ q⟩

theorem onto : Function.Surjective square :=
  fun z ↦ IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)

theorem open_square : IsOpenMap square :=
  isOpenMap_of_surjective_to_curve holo onto

-- Holomorphicity of a given function is detected even at the branch value.
example (g : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ (g ∘ square) (square ⁻¹' U) ↔
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ g U :=
  contMDiffOn_comp_curve_iff holo open_square onto hU

-- The identity function upstairs cannot descend. The regular fibers are disconnected.
example : ¬ Function.Surjective (holomorphicPullback holo) := by
  intro h
  let f : HolomorphicFunction ℂ ℂ := ⟨id, contMDiff_id⟩
  obtain ⟨g, hg⟩ := h f
  have he (x : ℂ) : g (square x) = x := congrArg (fun v : HolomorphicFunction ℂ ℂ ↦ v x) hg
  have h1 := he 1
  have h2 := he (-1)
  norm_num [square] at h1 h2
  have heq : (1 : ℂ) = -1 := h1.symm.trans h2
  norm_num at heq

open CurveDivisor Function.locallyFinsuppWithin
open scoped Classical

theorem parameter_zero : curveParameter (0 : ℂ) = id := by
  funext x
  change x - 0 = x
  simp

theorem square_index : ramificationIndexAt square 0 = 2 := by
  rw [ramificationIndexAt, show square 0 = 0 by simp [square], parameter_zero, Function.id_comp]
  have hi : curveOrderAt (id : ℂ → ℂ) 0 = 1 := by
    rw [← parameter_zero, curveOrderAt_curveParameter]
  change curveOrderAt (fun z : ℂ ↦ id z ^ 2) 0 = 2
  rw [curveOrderAt_pow contMDiffAt_id, hi]
  norm_num

def six : Function.locallyFinsupp ℂ ℤ := single 0 6

theorem six_eff : 0 ≤ six := single_nonneg.mpr (by norm_num)

-- The preferred value jumps at zero. Its pullback has order twelve there.
example :
    ((line six).pullback holo).vanishingOrder
      ((line six).pullbackSections holo (canonicalSection six six_eff)) 0 = 12 := by
  rw [LineCocycle.vanishingOrder_pullbackSections, square_index,
    vanishingOrder_canonicalSection]
  norm_num [six, square]

-- Divisibility must be tested on the section even on a trivial line.
example : (line six).HasSectionRoot (canonicalSection six six_eff) 3 ∧
    ¬ (line six).HasSectionRoot (canonicalSection six six_eff) 5 := by
  rw [LineCocycle.hasSectionRoot_iff_dvd (canonicalSection_ne_zero _ _) (by decide),
      LineCocycle.hasSectionRoot_iff_dvd (canonicalSection_ne_zero _ _) (by decide),
      zeroDivisor_canonicalSection]
  constructor
  · intro z
    by_cases hz : z = 0 <;> norm_num [six, hz]
  · intro h
    have h0 := h 0
    norm_num [six] at h0

example : (line six).picardClass * (line (-six)).picardClass = 1 := by
  rw [← picardClass_add, add_neg_cancel]
  exact map_one (toPicard ℂ)

-- The value of the meromorphic representative at the pole is irrelevant.
example (c : ℂ) :
    ∃! s : (line (single (0 : ℂ) (1 : ℤ))).sections,
      EqOn s.val (fun z : ℂ ↦ if z = 0 then c else z⁻¹) (regularSet (single 0 1)) := by
  rw [existsUnique_section_iff]
  have h : regularSet (single (0 : ℂ) (1 : ℤ)) = {0}ᶜ := by
    ext z
    by_cases hz : z = 0 <;> simp [regularSet, hz]
  rw [h]
  constructor
  · apply (contMDiffOn_id.inv₀ (by intro z hz; exact hz)).congr
    intro z hz
    simp [show z ≠ 0 from hz]
  · intro z hz
    have he : z = 0 := by
      by_contra hn
      simp [hn] at hz
    subst z
    rw [curveMeromorphicAt_pole_iff]
    refine ⟨fun _ ↦ 1, contMDiffAt_const, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hn : w ≠ 0 := hw
    simp [parameter_zero, hn]

namespace TwoPoints

open LineCocycle

def loc (j : Bool) : ℂ := if j then 1 else 0

def lines (_ : Bool) : LineCocycle ℂ ℂ Unit := trivial ℂ ℂ

def factors (j : Bool) : (lines j).sections :=
  ⟨fun z ↦ z - loc j, mem_trivial_sections_iff.mpr (contMDiff_id.sub contMDiff_const)⟩

-- On the fiber over one, z - 1 vanishes at one point and is nonzero
-- at the other. The minimum sees the component with exponent zero.
example : HasFiberRatioAt holo (factors true) 1 0 ∧
    (factors true).val 1 = 0 ∧ (factors true).val (-1) ≠ 0 := by
  have hn : ∀ x, square x ∉ ({1} : Set ℂ) → (factors true).val x ≠ 0 := by
    intro x hx
    change x - 1 ≠ 0
    intro h
    exact hx (by simp [square, sub_eq_zero.mp h])
  have hm : (factors true).val (-1) ≠ 0 := by
    change (-1 : ℂ) - 1 ≠ 0
    norm_num
  obtain ⟨q, hq, _⟩ := existsUnique_hasFiberRatioAt holo proper onto
    (finite_singleton 1) hn 1
  have he : q = 0 := (hq.eq_zero_iff (onto 1)).mpr ⟨-1, by norm_num [square], hm⟩
  exact ⟨he ▸ hq, sub_self _, hm⟩

theorem transverse : HasTransverseArcs lines factors := by
  intro j
  refine ⟨fun z ↦ z + loc j, contMDiffAt_id.add contMDiffAt_const, ?_, ?_⟩
  · change curveOrderAt (fun z : ℂ ↦ 1 * ((z + loc j) - loc j)) 0 = 1
    simp only [add_sub_cancel_right, one_mul]
    change curveOrderAt (id : ℂ → ℂ) 0 = 1
    rw [← parameter_zero, curveOrderAt_curveParameter]
  · intro i hi
    change 0 + loc j - loc i ≠ 0
    cases i <;> cases j <;> simp_all [loc]

def m (i : Bool) : ℕ := if i then 2 else 3
def a (i : Bool) : ℕ := if i then 3 else 5

-- Orders (9,15) allow exactly four copies of (2,3) even though the
-- residual section still vanishes at both points.
example (r : ℕ) :
    DividesSection ((weightedTensor lines m).powSection (weightedSection lines factors m) r)
      ((weightedTensor lines a).powSection (weightedSection lines factors a) 3) ↔ r ≤ 4 := by
  have hm : ∀ i, 0 < m i := by decide
  rw [(presents_weightedSection lines factors m).pow_divides_pow_iff
    (presents_weightedSection lines factors a) transverse hm, le_fiberFloor_iff a 3 hm]
  simp [Bool.forall_bool, m, a]
  omega

example :
    (weightedTensor lines (fun i ↦ 6 * m i)).HasSectionRoot
      (weightedSection lines factors (fun i ↦ 6 * m i)) 6 := by
  apply (presents_weightedSection _ _ _).hasSectionRoot
  exact fun i ↦ dvd_mul_right _ _

-- On the identity family the simple zero at the origin gives the
-- coprimality obstruction for any two component presentations.
example {n d : Bool → ℕ} (hn : ∀ i, 0 < n i)
    (h₀ : Presents lines factors n (factors false))
    (h₁ : Presents lines factors d (factors true)) :
    (Finset.univ.gcd n).Coprime (Finset.univ.gcd d) := by
  let := subsingleton_firstHomology_of_simplyConnected ℂ
  have h : (lines false).vanishingOrder (factors false) 0 = 1 := by
    change curveOrderAt (fun z : ℂ ↦ 1 * (z - 0)) 0 = 1
    simp only [one_mul, sub_zero]
    change curveOrderAt (id : ℂ → ℂ) 0 = 1
    rw [← parameter_zero, curveOrderAt_curveParameter]
  have h' : (factors true).val 0 ≠ 0 := by
    change (0 : ℂ) - 1 ≠ 0
    simp
  exact coprime_gcd_of_presentations (p := id) contMDiff_id Function.surjective_id
    isProperMap_id (fun _ _ ↦ isPreconnected_singleton) (v := factors true)
    hn h h' h₀ h₁

end TwoPoints

namespace Vertical

open LineCocycle TopologicalSpace

theorem hp : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (id : ℂ → ℂ) := contMDiff_id

theorem ho : IsOpenMap (id : ℂ → ℂ) := (Homeomorph.refl ℂ).isOpenMap

theorem hc : IsClosedMap (id : ℂ → ℂ) := (Homeomorph.refl ℂ).isClosedMap

def z : HolomorphicFunction ℂ ℂ := ⟨id, contMDiff_id⟩

theorem parameter : IsSingleParameter z 0 := by
  refine ⟨fun _ h ↦ h, ?_⟩
  change curveOrderAt (id : ℂ → ℂ) 0 = 1
  rw [← BranchedProjection.parameter_zero, curveOrderAt_curveParameter]

open scoped Topology in
-- The identity arc over the square map hits every nearby punctured
-- fiber. Its section has a finite positive order at the branch point.
example :
    Filter.map square (𝓝[≠] 0) = 𝓝[≠] 0 ∧
      curveOrderAt ((trivial ℂ ℂ).arcCoeff
        ((trivial ℂ ℂ).toOpen ⊤ (scalarSection z)) id) 0 = 1 := by
  constructor
  · apply map_nhdsNE_of_curveParameter (holo 0) (by simp [square])
    intro h
    have htop := curveOrderAt_eq_top.mpr h
    have hi := square_index
    rw [ramificationIndexAt, show square 0 = 0 by simp [square]] at hi
    rw [hi] at htop
    norm_num at htop
  · have hc : (trivial ℂ ℂ).arcCoeff ((trivial ℂ ℂ).toOpen ⊤ (scalarSection z)) id = id := by
      funext x
      exact ((trivial ℂ ℂ).openCoeff_apply ((trivial ℂ ℂ).toOpen ⊤ (scalarSection z))
        ((trivial ℂ ℂ).indexAt 0) ⟨x, Opens.mem_top _⟩).trans (one_mul x)
    rw [hc, ← parameter_zero, curveOrderAt_curveParameter]

-- The projection is not proper. The quotient exists on the whole plane.
example (L : LineCocycle (ℂ × ℂ) (ℂ × ℂ) Bool) (v : L.sections)
    (hv : ∀ a, v.val (a, 0) = 0) :
    ∃! w : L.sections, v = holomorphicPullback ProductProjection.proj_holo z • w := by
  apply existsUnique_div_of_vanish_on_regular_fiber (LinearEquiv.refl ℂ (ℂ × ℂ))
    ProductProjection.proj_holo parameter (fun x _ ↦ ProductProjection.proj_surj x)
  rintro ⟨a, b⟩ (h : b = 0)
  exact h.symm ▸ hv a

-- At the branch value the reduced fiber is still a point, but its
-- equation has order two. A simple zero does not suffice for division.
example : (∀ x, BranchedProjection.square x = 0 → z x = 0) ∧
    ¬ DividesSection (scalarSection (holomorphicPullback BranchedProjection.holo z))
      (scalarSection z) := by
  refine ⟨fun x hx ↦ by simpa [BranchedProjection.square, z] using hx, ?_⟩
  let T := holomorphicPullback BranchedProjection.holo z
  intro h
  obtain ⟨w, hw⟩ := scalarSection_divides_iff.mp h
  have ht : curveOrderAt T 0 = 2 := by
    have hh := BranchedProjection.square_index
    rw [ramificationIndexAt, show BranchedProjection.square 0 = 0 by
      simp [BranchedProjection.square], BranchedProjection.parameter_zero] at hh
    exact hh
  have he : curveOrderAt T 0 ≤ curveOrderAt z 0 := by
    apply (curveOrderAt_le_iff T.contMDiff.contMDiffAt z.contMDiff.contMDiffAt).mpr
    refine ⟨w.val, (mem_trivial_sections_iff.mp w.property).contMDiffAt, ?_⟩
    filter_upwards with x
    rw [mul_comm]
    exact congrFun (congrArg Subtype.val hw) x
  rw [ht, parameter.simple] at he
  norm_num at he

def u : (trivial ℂ ℂ).sections := scalarSection (z ^ 6)

def q (b : ℂ) : ℚ := if b = 0 then 6 else 0

abbrev U : Opens ℂ := ⊤
abbrev V := fiberTube hp.continuous U

def coordinate : HolomorphicFunction ℂ U := holomorphicPullback contMDiff_subtypeVal z
def T := holomorphicPullback (contMDiff_tubeProjection hp U) coordinate

def lines (_ : Unit) := trivial ℂ V
def s (_ : Unit) : (trivial ℂ V).sections := scalarSection T

theorem transverse : HasTransverseArcs lines s := by
  intro j
  let c : ℂ → V := fun y ↦ ⟨y, Opens.mem_top _⟩
  have hc : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ c :=
    (ContMDiff.subtypeVal_comp_iff V c).mp contMDiff_id
  refine ⟨c, hc 0, ?_, fun i hi ↦ (hi (Subsingleton.elim _ _)).elim⟩
  change curveOrderAt (fun y : ℂ ↦ 1 * y) 0 = 1
  simp only [one_mul]
  change curveOrderAt (id : ℂ → ℂ) 0 = 1
  rw [← parameter_zero, curveOrderAt_curveParameter]

theorem presentation (k : ℕ) :
    Presents lines s (fun _ ↦ k) (scalarSection (T ^ k)) := by
  let e := isoOfFactorEq (weightedTensor lines (fun _ ↦ k)) (trivial ℂ V) (by
    intro x
    filter_upwards [] with y
    simp [weightedTensor, lines, LineCocycle.trivial])
  refine ⟨e, ?_⟩
  apply Subtype.ext
  funext x
  change 1 * (∏ _ : Unit, T x ^ k) = T x ^ k
  simp

-- On the ramified fiber of the square map the unique ratio of a
-- simple zero is one half. Both sections use the same reduced equation.
private theorem half_ratio (q : ℚ) : HasFiberRatioAt holo (scalarSection z) 0 q ↔ q = 1 / 2 := by
  have hn : ∀ x, square x ∉ ({0} : Set ℂ) → (scalarSection z).val x ≠ 0 := by
    intro x hx
    change x ≠ 0
    rintro rfl
    exact hx (by simp [square])
  obtain ⟨q', _, huniq⟩ := existsUnique_hasFiberRatioAt holo proper onto
    (finite_singleton 0) hn 0
  have hhalf : HasFiberRatioAt holo (scalarSection z) 0 (1 / 2) := by
    right
    refine ⟨U, Opens.mem_top _, ?_, coordinate, ?_, Unit, inferInstance, inferInstance,
      fun _ ↦ Unit, lines, s, fun _ ↦ 2, fun _ ↦ 1, ?_, ?_, transverse,
      fun _ ↦ Nat.zero_lt_succ 1, ?_⟩
    · intro y _
      exact Set.mem_univ y
    · intro y
      rw [parameter_zero]
      rfl
    · exact presentation 2
    · have h := presentation 1
      rw [pow_one] at h
      exact h
    · norm_num
  exact ⟨fun h ↦ (huniq q h).trans (huniq _ hhalf).symm, fun he ↦ he.symm ▸ hhalf⟩

private def branchRatio (b : ℂ) : ℚ := if b = 0 then 1 / 2 else 0

private theorem branch (b : ℂ) : HasFiberRatioAt holo (scalarSection z) b (branchRatio b) := by
  by_cases hb : b = 0
  · subst b
    exact (half_ratio _).mpr (by simp [branchRatio])
  · left
    refine ⟨by simp [branchRatio, hb], fun x hx ↦ ?_⟩
    change x ≠ 0
    exact fun he ↦ hb (hx.symm.trans (by simp [he, square]))

-- Dividing out full fibers leaves a simple zero for the fifth power,
-- and no zero at the branch point for the sixth.
example :
    HasFiberRatioAt holo (floorRemainder open_square proper.isClosedMap onto branch 5)
      0 (1 / 2) ∧
    (floorRemainder open_square proper.isClosedMap onto branch 6).val 0 ≠ 0 := by
  constructor
  · have h := hasFiberRatioAt_floorRemainder open_square proper.isClosedMap onto branch 5 0
    have hf : ⌊(5 : ℚ) / 2⌋₊ = 2 := by
      exact Nat.floor_eq_iff (by norm_num) |>.mpr (by norm_num)
    norm_num [floorDivisor_apply, branchRatio, hf] at h
    exact h
  · have h := hasFiberRatioAt_floorRemainder open_square proper.isClosedMap onto branch 6 0
    obtain ⟨x, hx, hn⟩ := (h.eq_zero_iff (onto 0)).mp (by
      norm_num [floorDivisor_apply, branchRatio])
    have hz : x = 0 := by simpa [square] using hx
    exact hz ▸ hn

theorem ratio (b : ℂ) : HasFiberRatioAt hp u b (q b) := by
  by_cases hb : b = 0
  · subst b
    right
    refine ⟨U, Opens.mem_top _, ?_, coordinate, ?_, Unit, inferInstance, inferInstance,
      fun _ ↦ Unit, lines, s, fun _ ↦ 1, fun _ ↦ 6, ?_, presentation 6, transverse,
      fun _ ↦ Nat.zero_lt_one, ?_⟩
    · intro y _
      exact Set.mem_univ y
    · intro y
      rw [parameter_zero]
      rfl
    · have h := presentation 1
      rw [pow_one] at h
      exact h
    · simp [q]
  · left
    refine ⟨by simp [q, hb], ?_⟩
    intro x hx
    change x = b at hx
    exact pow_ne_zero 6 (hx ▸ hb)

theorem connected (b : ℂ) (_ : ∀ x, id x = b →
    Function.Surjective (mfderiv 𝓘(ℂ) 𝓘(ℂ) id x)) :
    IsPreconnected (id ⁻¹' {b}) := isPreconnected_singleton

-- On the identity family z^6 gives an effective divisor of multiplicity 6k.
def D (k : ℕ) := floorDivisor ho hc Function.surjective_id ratio k

example (k : ℕ) : D k 0 = (6 : ℤ) * k := by
  rw [D, floorDivisor_apply]
  have he : (k : ℚ) * q 0 = ↑(6 * k : ℕ) := by simp [q, mul_comm]
  rw [he, Nat.floor_natCast]
  simp

open CategoryTheory in
example (k : ℕ) :
    Nonempty ((CurveDivisor.line (D k)).moduleSheaf ≅
      (holomorphicPushforward hp).obj ((trivial ℂ ℂ).power k).moduleSheaf) :=
  ⟨floorDirectImageIso hp ho Function.surjective_id isProperMap_id
    connected ratio k⟩

example (k : ℕ) : ∃ e : (CurveDivisor.line (D k)).sections ≃ₗ[ℂ] ((trivial ℂ ℂ).power k).sections,
    e (CurveDivisor.canonicalSection _ (floorDivisor_nonneg ho hc
      Function.surjective_id ratio k)) = (trivial ℂ ℂ).powSection u k :=
  ⟨floorSectionsEquiv hp ho Function.surjective_id isProperMap_id
    connected ratio k,
    verticalSectionsEquiv_canonicalSection hp ho Function.surjective_id
      isProperMap_id connected _ _⟩

end Vertical

end BranchedProjection

namespace DoubleZero

open Filter TopologicalSpace
open scoped Topology

-- Both local equations vanish at zero. The transition there is still two.
def scale (i : Bool) : ℂ := if i then 2 else 1

theorem scale_ne_zero (i : Bool) : scale i ≠ 0 := by
  cases i <;> norm_num [scale]

def D : CartierEquations ℂ ℂ Bool where
  domain _ := ⊤
  indexAt _ := false
  mem_domain _ := trivial
  equation i z := scale i * z ^ 2
  regular i z _ := contMDiffAt_const.mul (contMDiffAt_id.pow 2)
  nonzero i z _ := by
    have h : ∃ᶠ w : ℂ in 𝓝 z, w ≠ 0 := by
      by_cases hz : z = 0
      · subst z
        have hh : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 := self_mem_nhdsWithin
        exact hh.frequently.filter_mono nhdsWithin_le_nhds
      · exact (continuousAt_id.eventually_ne hz).frequently
    exact h.mono fun w hw ↦ mul_ne_zero (scale_ne_zero i) (pow_ne_zero _ hw)
  agree i j _ _ _ := by
    refine ⟨fun _ ↦ scale j / scale i, contMDiffAt_const,
      div_ne_zero (scale_ne_zero j) (scale_ne_zero i), .of_forall fun z ↦ ?_⟩
    rw [← mul_assoc, div_mul_cancel₀ _ (scale_ne_zero i)]

example : D.factor false true 0 = 2 := by
  apply D.factor_eq (by trivial) (by trivial) (u := fun _ ↦ 2) continuousAt_const
  filter_upwards with z
  simp [D, scale]

example : D.line.orderAlong D.canonicalSection id = (2 : ℕ) := by
  rw [LineCocycle.orderAlong_eq_of_mem_domain D.canonicalSection contMDiffAt_id
    (show id 0 ∈ D.line.domain false from trivial)]
  have he : D.line.coeff D.canonicalSection.val false ∘ id = (id : ℂ → ℂ) ^ 2 := by
    funext z
    rw [Function.comp_apply, D.coeff_canonicalSection (x := id z) (i := false) (by trivial)]
    simp [D, scale]
  rw [he, analyticOrderAt_pow analyticAt_id]
  simp

example : (CartierEquations.ofSection D.line D.canonicalSection D.dense_ne_zero).equation false 0 = 0 := by
  rw [CartierEquations.ofSection_canonicalSection_equation (D := D) (by trivial)]
  simp [D, scale]

example : (CartierEquations.ofSection D.line D.canonicalSection D.dense_ne_zero).factor false true 0 = 2 := by
  rw [CartierEquations.ofSection_factor D.line D.canonicalSection D.dense_ne_zero (by trivial) (by trivial)]
  apply D.factor_eq (by trivial) (by trivial) (u := fun _ ↦ 2) continuousAt_const
  filter_upwards with z
  simp [D, scale]

example (z : ℂ) :
    (CartierEquations.ofSection (D.line.tensor D.line)
      (D.line.tensorSections D.line D.canonicalSection D.canonicalSection)
      (LineCocycle.dense_nonzero_tensorSections D.dense_ne_zero D.dense_ne_zero)).equation
        (false, false) z = z ^ 4 := by
  rw [CartierEquations.ofSection_equation]
  change (D.line.tensor D.line).coeff (D.canonicalSection.val * D.canonicalSection.val)
    (false, false) z = z ^ 4
  rw [LineCocycle.tensor_coeff_mul, D.coeff_canonicalSection (by trivial)]
  simp [D, scale]
  ring

end DoubleZero

namespace Germs

open Filter SeveralComplexVariables
open scoped Topology

example : UniqueFactorizationMonoid (AnalyticGerm ℂ (0 : ℂ × ℂ)) := inferInstance

example : IsNoetherianRing (AnalyticGerm ℂ (0 : ℂ × ℂ)) := inferInstance

-- At a branch point the two roots need not be individually holomorphic.
-- The coefficients of the remainder are single-valued.
def branch (p : ℂ × ℂ) : ℂ := p.2 ^ 2 - p.1

theorem order_branch : analyticOrderAt (fun w : ℂ ↦ branch (0, w)) 0 = (2 : ℕ) := by
  simp only [branch, sub_zero]
  change analyticOrderAt ((id : ℂ → ℂ) ^ 2) 0 = _
  rw [analyticOrderAt_pow analyticAt_id]
  simp

example :
    ∃ u : ℂ × ℂ → ℂ, ∃ a : Fin 2 → ℂ → ℂ, IsWeierstrassPreparationAt branch u a := by
  obtain ⟨u, a, h, _⟩ := exists_isWeierstrassPreparationAt_of_finiteDimensional
    (f := branch) ((analyticAt_snd.pow 2).sub analyticAt_fst) order_branch
  exact ⟨u, a, h⟩

example {q : ℂ × ℂ → ℂ} {a : Fin 2 → ℂ → ℂ}
    (h : IsWeierstrassDivisionAt branch (fun p ↦ p.2 ^ 3) q a) :
    q =ᶠ[𝓝 0] Prod.snd ∧ a 1 =ᶠ[𝓝 0] id := by
  let b : Fin 2 → ℂ → ℂ := fun j z ↦ if j = 0 then 0 else z
  have hd : IsWeierstrassDivisionAt branch (fun p ↦ p.2 ^ 3) Prod.snd b := by
    refine ⟨analyticAt_snd, ?_, .of_forall fun p ↦ ?_⟩
    · intro j
      by_cases hj : j = 0
      · simp only [b, hj, ite_true]
        exact analyticAt_const
      · simp only [b, ite_eq_right hj]
        exact analyticAt_id
    · simp [branch, weierstrassRemainder, Fin.sum_univ_two, b]
      ring
  obtain ⟨_, _, _, uniq⟩ := exists_isWeierstrassDivisionAt_of_finiteDimensional
    (f := branch) (g := fun p ↦ p.2 ^ 3) ((analyticAt_snd.pow 2).sub analyticAt_fst)
      (analyticAt_snd.pow 3) order_branch
  obtain ⟨hq, ha⟩ := uniq q a h
  obtain ⟨hq', ha'⟩ := uniq _ _ hd
  exact ⟨hq.symm.trans hq', (ha 1).symm.trans (ha' 1)⟩

-- Two branches with the same two exponents give one equation.
-- The third branch has weight zero in the second product.
example :
    markedProduct (R := ℕ) ![2, 3, 5] ![2, 2, 3] ![1, 1, 0] (2, 1) = 6 ∧
    markedProduct (R := ℕ) ![2, 3, 5] ![2, 2, 3] ![1, 1, 0] (3, 0) = 5 ∧
    markedProduct (R := ℕ) ![2, 3, 5] ![2, 2, 3] ![1, 1, 0] (1, 4) = 1 := by
  decide

-- A doubled branch meets a triple branch. The second function is a unit
-- on the triple branch away from the crossing.
def crossing (p : ℂ × ℂ) : ℂ := p.1 ^ 2 * p.2 ^ 3

theorem crossing_ne_zero : ¬ crossing =ᶠ[𝓝 0] 0 := by
  intro h
  have ht : Tendsto (fun z : ℂ ↦ (z, z)) (𝓝[≠] 0) (𝓝 0) :=
    (tendsto_id.prodMk_nhds tendsto_id).mono_left nhdsWithin_le_nhds
  have hn : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 := self_mem_nhdsWithin
  obtain ⟨z, hz, he⟩ := (hn.and (ht.eventually h)).exists
  exact mul_ne_zero (pow_ne_zero 2 hz) (pow_ne_zero 3 hz) he

example :
    ∃ (n : ℕ) (_ : Nonempty (Fin n)) (s : Fin n → ℂ × ℂ → ℂ) (m a : Fin n → ℕ),
      ∀ᶠ y in 𝓝 (0 : ℂ × ℂ), ReducedEquationsAt crossing Prod.fst s m a y := by
  have hf : AnalyticAt ℂ crossing 0 := (analyticAt_fst.pow 2).mul (analyticAt_snd.pow 3)
  obtain ⟨n, s, m, a, h, _, hn⟩ :=
    exists_reducedEquationsAt hf analyticAt_fst crossing_ne_zero
      (.of_forall fun y hy ↦ by simp [crossing, hy])
  exact ⟨n, h.nonempty (by simp [crossing]), s, m, a, hn⟩

end Germs

namespace Crossing

open PuncturedLine Function

-- The fiber at one consists of the two coordinate axes. Removing the fiber
-- at zero leaves a family over the punctured line with a singular fiber.
def productPlusOne (x : ℂ × ℂ) : ℂ := x.1 * x.2 + 1

theorem holo : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ productPlusOne :=
  ((contDiff_fst.mul contDiff_snd).add contDiff_const).contMDiff

theorem onto : Surjective productPlusOne := fun y ↦ ⟨(1, y - 1), by simp [productPlusOne]⟩

theorem critical : ¬ Surjective (mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) productPlusOne (0, 0)) := by
  have hf := (hasFDerivAt_fst (𝕜 := ℂ) (p := ((0 : ℂ), (0 : ℂ)))).mul
    (hasFDerivAt_snd (𝕜 := ℂ) (p := ((0 : ℂ), (0 : ℂ))))
  have hz : fderiv ℂ productPlusOne (0, 0) = 0 := by
    exact (hf.add_const 1).fderiv.trans (by apply ContinuousLinearMap.ext; intro v; simp)
  rw [mfderiv_eq_fderiv, hz]
  intro h
  let e := NormedSpace.fromTangentSpace (𝕜 := ℂ) (productPlusOne (0, 0))
  obtain ⟨v, hv⟩ := h (e.symm 1)
  simpa using congrArg e hv

theorem connected_fiber (b : ℂ) : IsConnected (productPlusOne ⁻¹' {b}) := by
  by_cases hb : b = 1
  · subst b
    have he : productPlusOne ⁻¹' {1} =
        range (fun z : ℂ ↦ (z, (0 : ℂ))) ∪ range (fun z : ℂ ↦ ((0 : ℂ), z)) := by
      ext ⟨x, y⟩
      simp [productPlusOne, or_comm, eq_comm]
    rw [he]
    exact IsConnected.union ⟨(0, 0), ⟨0, rfl⟩, ⟨0, rfl⟩⟩
      (isConnected_range (continuous_id.prodMk continuous_const))
      (isConnected_range (continuous_const.prodMk continuous_id))
  let j : base → ℂ × ℂ := fun z ↦ (z.val, (b - 1) / z.val)
  have hc : Continuous j :=
    continuous_subtypeVal.prodMk (continuous_const.div continuous_subtypeVal (fun z ↦ z.property))
  have he : productPlusOne ⁻¹' {b} = range j := by
    ext ⟨x, y⟩
    constructor
    · intro h
      change x * y + 1 = b at h
      have hx : x ≠ 0 := by
        rintro rfl
        exact hb (by simpa using h.symm)
      refine ⟨⟨x, hx⟩, Prod.ext rfl ?_⟩
      change (b - 1) / x = y
      rw [div_eq_iff hx, ← h]
      ring
    · rintro ⟨z, hz⟩
      rw [← hz]
      change z.val * ((b - 1) / z.val) + 1 = b
      rw [mul_div_cancel₀ _ (show z.val ≠ 0 from z.property)]
      ring
  rw [he]
  exact isConnected_range hc

abbrev Source := fiberTube holo.continuous base

instance : ConnectedSpace Source := by
  have hd : Dense {b : ℂ | IsPreconnected (productPlusOne ⁻¹' {b})} :=
    dense_univ.mono (fun b _ ↦ (connected_fiber b).isPreconnected)
  exact isConnected_iff_connectedSpace.mp
    (isConnected_preimage_of_dense_fibers holo.continuous
      (isOpenMap_of_surjective_to_curve holo onto) onto hd base.isOpen
      (isConnected_iff_connectedSpace.mpr (inferInstanceAs (ConnectedSpace base))))

-- Every positive order occurs as the order of a cyclic quotient of H₁.
example {n : ℕ} (hn : 0 < n) :
    ∃ χ : Multiplicative (FirstHomology Source) →* rootsOfUnity n ℂ, Surjective χ := by
  let := connected hn
  let : Nontrivial base :=
    ⟨⟨⟨1, one_ne_zero⟩, ⟨2, two_ne_zero⟩, fun h ↦ by
      have he : (1 : ℂ) = 2 := congrArg Subtype.val h
      norm_num at he⟩⟩
  have hs := surjective_firstHomology_map_curve (contMDiff_tubeProjection holo base)
    (surjective_tubeProjection holo.continuous onto base)
    (fun b _ ↦ (isConnected_fiber_tubeProjection holo.continuous b
      (connected_fiber b.val)).isPreconnected)
  obtain ⟨χ, hχ, _⟩ := CanonicalRoot.exists_firstHomology_character
    (s := frame n) (hn := hn) (hs := frame_ne_zero n)
  let p : C(Source, base) := ⟨_, (contMDiff_tubeProjection holo base).continuous⟩
  refine ⟨χ.comp (FirstHomology.map p).toMultiplicative, ?_⟩
  intro y
  obtain ⟨u, rfl⟩ := hχ y
  obtain ⟨v, hv⟩ := hs u.toAdd
  refine ⟨Multiplicative.ofAdd v, ?_⟩
  exact congrArg (fun t ↦ χ (Multiplicative.ofAdd t)) hv

end Crossing

namespace MovingEquation

open Filter Metric Complex
open scoped Topology

-- A test system of equations on one closed disk. The inside reading
-- is at the moving point s. The multiplier depends on both variables.
def P : ParametricCharts Unit ℂ where
  K _ := closedBall 0 1
  compact _ := isCompact_closedBall _ _
  overlap _ _ := Prod.snd ⁻¹' ball 0 1
  isOpen_overlap _ _ := isOpen_ball.preimage continuous_snd
  coord _ _ := Prod.snd
  factor _ _ z := exp (z.2 * (z.1 - z.2))
  mem_interior _ _ _ hz := ball_subset_interior_closedBall hz
  analytic_coord _ _ _ _ := analyticAt_snd
  analytic_factor _ _ _ _ := (analyticAt_snd.mul (analyticAt_fst.sub analyticAt_snd)).cexp

theorem separates {s : ℂ} (hs : s ∈ ball (0 : ℂ) 1) : P.Separates s () 0 := by
  intro g hg hz i x hx
  have h (y : ℂ) (hy : y ∈ interior (P.K ())) :
      g () y - exp (s * (y - s)) * g () s = 0 :=
    hg.2 () () y hy hs
  have h0 := h 0 (ball_subset_interior_closedBall (mem_ball_self one_pos))
  rw [hz, zero_sub, neg_eq_zero, mul_eq_zero] at h0
  have hs0 := h0.resolve_left (exp_ne_zero _)
  simpa [hs0] using h x hx

-- Give the theorem a section of each slice without supplying
-- differentiability of the family.
example : ∃ f : ℂ → Unit → ℂ → ℂ, ∀ᶠ s in 𝓝 (0 : ℂ),
    P.SectionAt s (f s) ∧ f s () 0 = 1 ∧
    ∀ i, ∀ x ∈ interior (P.K i), AnalyticAt ℂ (fun z : ℂ × ℂ ↦ f z.2 i z.1) (x, s) := by
  have h : ∀ᶠ s in 𝓝 (0 : ℂ), s ∈ ball (0 : ℂ) 1 := ball_mem_nhds _ one_pos
  apply (separates (mem_ball_self one_pos)).exists_analytic_family
    (ball_subset_interior_closedBall (mem_ball_self one_pos))
  · exact h.mono fun _ hs _ _ _ ↦ ⟨(), hs⟩
  · filter_upwards with s
    refine ⟨fun _ x ↦ exp (s * x), ⟨fun _ _ _ ↦
      (analyticAt_const.mul analyticAt_id).cexp, ?_⟩, (), 0, mem_closedBall_self zero_le_one,
      exp_ne_zero _⟩
    intro i j x _ _
    change exp (s * x) - exp (s * (x - s)) * exp (s * s) = 0
    rw [← exp_add, mul_sub, sub_add_cancel, sub_self]
  · exact h.mono fun _ hs _ _ _ ↦ separates hs

end MovingEquation

namespace ProductFamily

open TopologicalSpace

attribute [local instance] productCharts isManifold_product

abbrev Surface := ℂ × ℂ
abbrev Total := Surface × ℂ

variable (Y : Type) [TopologicalSpace Y] [ChartedSpace Surface Y] [IsManifold 𝓘(ℂ, Surface) ∞ Y]

omit [IsManifold 𝓘(ℂ, Surface) ∞ Y] in
theorem projection : ContMDiff 𝓘(ℂ, Total) 𝓘(ℂ) ∞ (Prod.snd : Y × ℂ → ℂ) :=
  contMDiff_product_snd

-- A frame of degree twelve with a fixed component over the family.
def HasFamily (d : ℕ) (P : ∀ (Z : Type) [TopologicalSpace Z] [ChartedSpace Surface Z], Prop) : Prop :=
  ∃ (U : Opens ℂ), 0 ∈ U ∧
    ∃ (s : canonicalPower Total (fiberTube (projection Y).continuous U) 12)
      (hs : ∀ x, s.val x ≠ 0) (a : CanonicalRoot (n := 12) s (by decide) hs),
      Nat.card a.componentGroup = d ∧
      IsProperMap (tubeProjection (projection Y).continuous U ∘ a.componentBase) ∧
      ∀ c : U, IsConnected ((tubeProjection (projection Y).continuous U ∘ a.componentBase) ⁻¹' {c}) ∧
        fiberOrder (LinearEquiv.refl ℂ Total) (projection Y) surjective_mfderiv_product_snd c.val = d ∧
        IsCoveringMap (componentFiberBase (projection Y) c a) ∧
        (let C := componentFiberAtlas (LinearEquiv.refl ℂ Total) (projection Y)
          surjective_mfderiv_product_snd c a
         letI := C.chartedSpace
         P ↥((tubeProjection (projection Y).continuous U ∘ a.componentBase) ⁻¹' {c}))

theorem connected_fibers [ConnectedSpace Y] (c : ℂ) :
    IsConnected ((Prod.snd : Y × ℂ → ℂ) ⁻¹' {c}) := by
  let A := regularFiberAtlas (LinearEquiv.refl ℂ Total) (projection Y) c
    (fun x _ ↦ surjective_mfderiv_product_snd x)
  let := A.chartedSpace
  exact isConnected_iff_connectedSpace.mpr
    ((productFiberEquiv Surface ℂ Y c).toHomeomorph.connectedSpace_iff.mpr inferInstance)

open LineCocycle CategoryTheory in
-- No section over a tube or descent map is supplied, even above zero.
example [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] :
    ∃ A : LineCocycle ℂ ℂ ℂ, Nonempty (A.moduleSheaf ≅
      (holomorphicPushforward (projection Y)).obj (trivial Total (Y × ℂ)).moduleSheaf) := by
  let e := LinearEquiv.refl ℂ Total
  have hpr : IsProperMap (Prod.snd : Y × ℂ → ℂ) := isProperMap_snd_of_compactSpace
  apply exists_directImageLine_off_discrete (projection Y) hpr
    (isClosed_singleton (x := (0 : ℂ))) (Set.finite_singleton _).isDiscrete
    (fun _ _ x _ ↦ surjective_mfderiv_product_snd x)
  intro b _
  let C := regularFiberAtlas e (projection Y) b (fun x _ ↦ surjective_mfderiv_product_snd x)
  let := C.chartedSpace
  let := C.isManifold
  let := isConnected_iff_connectedSpace.mp (connected_fibers Y b)
  let : CompactSpace ↥((Prod.snd : Y × ℂ → ℂ) ⁻¹' {b}) :=
    isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)
  rw [regularFiberSectionDimension_eq_finrank, regularFiberSections_eq _ _ _ _ C]
  exact (isTrivial_trivial Surface ↥((Prod.snd : Y × ℂ → ℂ) ⁻¹' {b})).finrank_eq_one

open LineCocycle CategoryTheory in
-- Construct a base line from extensions, with no descent isomorphism
-- supplied. A different pullback of a local frame is used at each point.
example [CompactSpace Y] [ConnectedSpace Y] {ι : Type*} (L : LineCocycle ℂ ℂ ι) :
    ∃ A : LineCocycle ℂ ℂ ℂ, Nonempty (A.moduleSheaf ≅ (holomorphicPushforward (projection Y)).obj
      (L.pullback (projection Y)).moduleSheaf) := by
  let e := LinearEquiv.refl ℂ Total
  let K := L.pullback (projection Y)
  let hd := fun x : Y × ℂ ↦ surjective_mfderiv_product_snd (F := Surface) (D := ℂ) x
  apply exists_directImageLine_of_nonzero_restrictions e (projection Y) K hd
  · intro b
    let C := regularFiberAtlas e (projection Y) b (fun x _ ↦ hd x)
    let := C.chartedSpace
    let := C.isManifold
    let := isConnected_iff_connectedSpace.mp (connected_fibers Y b)
    let : CompactSpace ↥((Prod.snd : Y × ℂ → ℂ) ⁻¹' {b}) := isCompact_iff_compactSpace.mp
      (isProperMap_snd_of_compactSpace.isCompact_preimage (isCompact_singleton (x := b)))
    let U := L.domain (L.indexAt b)
    let c : U := ⟨b, L.mem_domain b⟩
    let s := L.pullbackOn (projection Y) U (L.localFrame (le_refl U))
    have ht : (K.pullback C.contMDiff_val).IsTrivial :=
      ⟨K.restrictToRegularFiber e (projection Y) c (fun x _ ↦ hd x) s,
        fun x ↦ L.localFrame_ne_zero (le_refl U) (tubeProjection (projection Y).continuous U
          (fiberToTube (projection Y) c x))⟩
    exact ht.finrank_eq_one
  · intro b
    let U := L.domain (L.indexAt b)
    let c : U := ⟨b, L.mem_domain b⟩
    refine ⟨U, c.property, L.pullbackOn (projection Y) U (L.localFrame (le_refl U)),
      (K.restrictToRegularFiber_ne_zero_iff e (projection Y) c _ _).mpr ?_⟩
    exact ⟨⟨(Classical.arbitrary Y, b), c.property⟩, rfl, L.localFrame_ne_zero (le_refl U) c⟩

open CategoryTheory in
-- An arbitrary line on the base descends on every open. In local frames
-- the inverse image of a section is the original pointwise pullback.
theorem descent [CompactSpace Y] [ConnectedSpace Y] {ι : Type*}
    (L : LineCocycle ℂ ℂ ι) (U : Opens ℂ) :
    Function.Bijective (L.pullbackOn (projection Y) U) ∧
      Function.Bijective (L.pullbackSections (projection Y)) ∧
      Function.Injective (PicardGroup.pullback (projection Y)) ∧
      ∃ e : L.moduleSheaf ≅ (holomorphicPushforward (projection Y)).obj
          (L.pullback (projection Y)).moduleSheaf,
        ∀ s : L.sectionsOn U, e.hom.val.app (Opposite.op U) s = L.pullbackOn (projection Y) U s := by
  have hs : Function.Surjective (Prod.snd : Y × ℂ → ℂ) := Prod.snd_surjective
  have ho := isOpenMap_of_surjective_to_curve (projection Y) hs
  have hpr : IsProperMap (Prod.snd : Y × ℂ → ℂ) := isProperMap_snd_of_compactSpace
  have hc (b : ℂ) (_ : ∀ x : Y × ℂ, x.2 = b →
      Function.Surjective (mfderiv 𝓘(ℂ, Total) 𝓘(ℂ) Prod.snd x)) :
      IsPreconnected ((Prod.snd : Y × ℂ → ℂ) ⁻¹' {b}) := (connected_fibers Y b).isPreconnected
  exact ⟨L.bijective_pullbackOn_curve (projection Y) ho hs hpr hc U,
    L.bijective_pullbackSections_curve (projection Y) ho hs hpr hc,
    PicardGroup.injective_pullback_curve (projection Y) ho hs hpr hc,
    L.curvePullbackDirectImageIso (projection Y) ho hs hpr hc,
    L.curvePullbackDirectImageIso_hom_app (projection Y) ho hs hpr hc U⟩

open LineCocycle CategoryTheory in
-- Test nonvanishing on a positive-dimensional fiber using the
-- direct image of the pulled back trivial line.
example [CompactSpace Y] [ConnectedSpace Y] (b : ℂ) :
    ∃ φ : (trivial ℂ ℂ).moduleSheaf ≅
        (holomorphicPushforward (projection Y)).obj (trivial Total (Y × ℂ)).moduleSheaf,
      ∀ x : Y × ℂ, x.2 = b → (evaluationHom (projection Y) φ.hom).val x ≠ 0 := by
  obtain ⟨_, _, _, φ, _⟩ := descent Y (trivial ℂ ℂ) ⊤
  refine ⟨φ, evaluationHom_ne_zero_of_torsion (LinearEquiv.refl ℂ Total)
    (projection Y) (K := trivial Total (Y × ℂ)) φ b
    (fun x _ ↦ surjective_mfderiv_product_snd x)
    (isProperMap_snd_of_compactSpace.isCompact_preimage isCompact_singleton)
    (connected_fibers Y b).isPreconnected ?_⟩
  let C := regularFiberAtlas (LinearEquiv.refl ℂ Total) (projection Y) b
    (fun x _ ↦ surjective_mfderiv_product_snd x)
  let := C.chartedSpace
  let := C.isManifold
  refine ⟨1, by decide, ?_⟩
  rw [Nat.cast_one, power_one]
  exact isTrivial_trivial _ _

-- A common exponent need not be the exact order. On a surface of
-- order six the positive twelfth power gives a frame near any fiber,
-- while every section of the negative sixth power extends as well.
example [CompactSpace Y] [ConnectedSpace Y] (h : canonicalOrder Surface Y = 6) (b : ℂ) :
    (∃ (W : Opens ℂ) (s : canonicalPower Total (fiberTube (projection Y).continuous W) 12),
       b ∈ W ∧ ∀ x, s.val x ≠ 0) ∧
    ∃ W : Opens ℂ, b ∈ W ∧ ∀ c : W,
      Function.Surjective (fiberRestrictionFromTube (LinearEquiv.refl ℂ Total) (projection Y)
        surjective_mfderiv_product_snd c (-6)) := by
  let e := LinearEquiv.refl ℂ Total
  have hpr : IsProperMap (Prod.snd : Y × ℂ → ℂ) := isProperMap_snd_of_compactSpace
  have he (c : ℂ) : fiberOrder e (projection Y) surjective_mfderiv_product_snd c = 6 :=
    (fiberOrder_product_snd c).trans h
  constructor
  · exact exists_tube_frame_of_fiberOrder_dvd e (projection Y) surjective_mfderiv_product_snd hpr
      (connected_fibers Y) (by decide : 0 < 12) (fun c ↦ by rw [he]; decide) b
  · apply exists_surjective_fiberRestrictionFromTube e (projection Y)
      surjective_mfderiv_product_snd hpr (-6) _ b
    intro c
    let : CompactSpace ↥((Prod.snd : Y × ℂ → ℂ) ⁻¹' {c}) :=
      isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)
    let := isConnected_iff_connectedSpace.mp (connected_fibers Y c)
    rw [fiberSectionDimension_canonical_of_order e (projection Y)
      surjective_mfderiv_product_snd c (by rw [he]; decide) (-6), he]
    decide

-- The chosen section vanishes over b - 1 and is a frame over b.
-- Only the latter fact is used to pass to a smaller neighborhood.
theorem order_from_extensions [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    (s : canonicalPower Surface Y 12) (hs : ∀ y, s.val y ≠ 0) :
    IsLocallyConstant (fiberOrder (LinearEquiv.refl ℂ Total) (projection Y)
      surjective_mfderiv_product_snd) := by
  have hpos : 0 < canonicalOrder Surface Y := by
    have hmem : 12 ∈ trivialDegrees Surface Y := mem_trivialDegrees_iff.mpr ⟨s.val, s.property, hs⟩
    have hdiv := (mem_trivialDegrees_iff_order_dvd _ _ _).mp hmem
    exact Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hdiv)
  refine isLocallyConstant_fiberOrder_of_extension _ _ _ isProperMap_snd_of_compactSpace
    (connected_fibers Y) (fun b ↦ ?_) ?_
  · rw [fiberOrder_product_snd]; exact hpos
  intro b
  let t : canonicalPower ℂ ℂ 12 := ⟨fun z ↦ z - b + 1,
    mem_canonicalPower_model_iff.mpr ((contDiff_id.sub contDiff_const).add contDiff_const)⟩
  let W : Opens ℂ := ⊤
  let u := canonicalPowerToOpen (fiberTube (projection Y).continuous W) 12 (canonicalPowerProduct 12 s t)
  refine ⟨W, trivial, 12, u, by decide, ?_⟩
  let y := Classical.arbitrary Y
  let x : ↥((Prod.snd : Y × ℂ → ℂ) ⁻¹' {b}) := ⟨(y, b), rfl⟩
  have h := (fiberRestrictionFromTube_ne_zero_iff (LinearEquiv.refl ℂ Total) (projection Y)
    surjective_mfderiv_product_snd (W := W) ⟨b, trivial⟩ 12 u x).mpr
    (show s.val y * (b - b + 1) ≠ 0 by simp [hs y])
  intro hzero
  exact h (congrArg (fun v ↦ v.val x) hzero)

theorem family_cover (X : Type) [TopologicalSpace X] [ChartedSpace Surface X]
    [IsManifold 𝓘(ℂ, Surface) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    {d : ℕ} (he : canonicalOrder Surface X = d) (h12 : 12 ∈ trivialDegrees Surface X) :
    ∃ (U : Opens ℂ), 0 ∈ U ∧ ConnectedSpace (fiberTube (projection X).continuous U) ∧
    ∃ (s : canonicalPower Total (fiberTube (projection X).continuous U) 12)
      (hs : ∀ x, s.val x ≠ 0) (a : CanonicalRoot (n := 12) s (by decide) hs),
      Nat.card a.componentGroup = d ∧
      IsProperMap (tubeProjection (projection X).continuous U ∘ a.componentBase) ∧
      ∀ c : U, IsConnected ((tubeProjection (projection X).continuous U ∘ a.componentBase) ⁻¹' {c}) ∧
        fiberOrder (LinearEquiv.refl ℂ Total) (projection X) surjective_mfderiv_product_snd c.val = d ∧
        IsCoveringMap (componentFiberBase (projection X) c a) := by
  obtain ⟨f, hf, hf₀⟩ := mem_trivialDegrees_iff.mp h12
  let s : canonicalPower Surface X 12 := ⟨f, hf⟩
  let t : canonicalPower ℂ ℂ 12 :=
    ⟨fun _ ↦ 1, mem_canonicalPower_model_iff.mpr contDiff_const⟩
  let v : canonicalPower Total (X × ℂ) 12 := canonicalPowerProduct 12 s t
  have hv : ∀ x, v.val x ≠ 0 := canonicalPowerProduct_ne_zero 12 s t hf₀ (fun _ ↦ one_ne_zero)
  have hpr : IsProperMap (Prod.snd : X × ℂ → ℂ) := isProperMap_snd_of_compactSpace
  obtain ⟨U, hU, -, -, hcon, hall⟩ := exists_tube_connected_componentProjection
    (projection X) surjective_mfderiv_product_snd hpr (connected_fibers X)
    (show (0 : ℂ) ∈ (⊤ : Opens ℂ) from trivial)
  let := hcon
  let w := canonicalPowerToOpen (fiberTube (projection X).continuous U) 12 v
  have hw : ∀ x, w.val x ≠ 0 := fun x ↦ hv x.val
  obtain ⟨a, -⟩ := CanonicalRoot.surjective_base (s := w) (n := 12)
    (hn := by decide) (hs := hw) (Classical.arbitrary _)
  refine ⟨U, hU, hcon, w, hw, a, ?_, isProperMap_componentProjection (projection X) a hpr, ?_⟩
  · let c : U := ⟨0, hU⟩
    let : ConnectedSpace ↥((Prod.snd : X × ℂ → ℂ) ⁻¹' {c.val}) :=
      isConnected_iff_connectedSpace.mp (connected_fibers X c.val)
    let : CompactSpace ↥((Prod.snd : X × ℂ → ℂ) ⁻¹' {c.val}) :=
      isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)
    rw [← fiberOrder_eq_card_componentGroup (LinearEquiv.refl ℂ Total) (projection X)
      surjective_mfderiv_product_snd c a (hall a c).isPreconnected]
    exact (fiberOrder_product_snd c.val).trans he
  · intro c
    exact ⟨hall a c, (fiberOrder_product_snd c.val).trans he,
      isCoveringMap_componentFiberBase (LinearEquiv.refl ℂ Total) (projection X)
        surjective_mfderiv_product_snd c a⟩

theorem family_from_torus_cover (X : Type) [TopologicalSpace X] [ChartedSpace Surface X]
    [IsManifold 𝓘(ℂ, Surface) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (h : HasTorusCover Surface X) :
    HasFamily X (canonicalOrder Surface X) (fun Z _ _ ↦ IsComplexTorus Surface Z) := by
  obtain ⟨U, hU, hcon, w, hw, a, ha, hp, hall⟩ :=
    family_cover X rfl (h.twelve_mem_trivialDegrees (by simp))
  refine ⟨U, hU, w, hw, a, ha, hp, ?_⟩
  intro c
  obtain ⟨hc', hd, hcov⟩ := hall c
  refine ⟨hc', hd, hcov, ?_⟩
  let A := regularFiberAtlas (LinearEquiv.refl ℂ Total) (projection X) c.val
    (fun x _ ↦ surjective_mfderiv_product_snd x)
  let := A.chartedSpace
  let := A.isManifold
  let : ConnectedSpace ↥((Prod.snd : X × ℂ → ℂ) ⁻¹' {c.val}) :=
    isConnected_iff_connectedSpace.mp (connected_fibers X c.val)
  let j := (productFiberEquiv Surface ℂ X c.val).symm
  let : CompactSpace ↥((Prod.snd : X × ℂ → ℂ) ⁻¹' {c.val}) :=
    j.surjective.compactSpace j.continuous
  have ht := (hasTorusCover_iff_of_compact_localDiffeomorph
    (productFiberEquiv Surface ℂ X c.val).isLocalDiffeomorph).mpr h
  exact torus_componentFiber (LinearEquiv.refl ℂ Total) (projection X)
    surjective_mfderiv_product_snd c a hc'.isPreconnected ht (by simp [Surface])

-- The family result takes the intrinsic bielliptic hypothesis.
example (h : IsBiellipticSurface Surface Y) :
    HasFamily Y (canonicalOrder Surface Y) (fun Z _ _ ↦ IsComplexTorus Surface Z) := by
  let := h.1.hausdorff
  let := h.1.compact
  let := h.1.connected
  exact family_from_torus_cover Y h.hasTorusCover

example : ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace Surface X)
    (_ : IsManifold 𝓘(ℂ, Surface) ∞ X), HasTorusCover Surface X ∧
      HasFamily X 6 (fun Z _ _ ↦ IsComplexTorus Surface Z) := by
  obtain ⟨X, tX, cX, mX, h₀, hk, hc, h, he⟩ :=
    (exists_surface_of_torus_order_iff 6).mpr (by decide)
  exact ⟨X, tX, cX, mX, h, he ▸ family_from_torus_cover X h⟩

-- All four secondary orders use the same exponent. For every parameter
-- the surface above the fiber is primary and has first Betti number three.
example (d : ℕ) (hd : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace Surface X)
      (_ : IsManifold 𝓘(ℂ, Surface) ∞ X), IsSecondaryKodairaSurface Surface X ∧
        canonicalOrder Surface X = d ∧ firstBettiNumber X = 1 ∧
        HasFamily X d (fun Z _ _ ↦ IsPrimaryKodairaSurface Surface Z ∧ firstBettiNumber Z = 3) := by
  obtain ⟨X, tX, cX, mX, h, he⟩ := (exists_secondary_of_order_iff d).mpr hd
  let := h.1.hausdorff
  let := h.1.connected
  let := h.1.compact
  obtain ⟨U, hU, hcon, w, hw, a, ha, hp, hall⟩ := family_cover X he h.twelve_mem_trivialDegrees
  refine ⟨X, tX, cX, mX, h, he, h.firstBettiNumber_eq_one, U, hU, w, hw, a, ha, hp, ?_⟩
  intro c
  obtain ⟨hc', hd, hcov⟩ := hall c
  refine ⟨hc', hd, hcov, ?_⟩
  let A := regularFiberAtlas (LinearEquiv.refl ℂ Total) (projection X) c.val
    (fun x _ ↦ surjective_mfderiv_product_snd x)
  let := A.chartedSpace
  let := A.isManifold
  let : ConnectedSpace ↥((Prod.snd : X × ℂ → ℂ) ⁻¹' {c.val}) :=
    isConnected_iff_connectedSpace.mp (connected_fibers X c.val)
  let j := (productFiberEquiv Surface ℂ X c.val).symm
  let : CompactSpace ↥((Prod.snd : X × ℂ → ℂ) ⁻¹' {c.val}) :=
    j.surjective.compactSpace j.continuous
  have ht := h.of_compact_localDiffeomorph (productFiberEquiv Surface ℂ X c.val).isLocalDiffeomorph
  let C := componentFiberAtlas (LinearEquiv.refl ℂ Total) (projection X)
    surjective_mfderiv_product_snd c a
  let := C.chartedSpace
  have hz := primaryCover_componentFiberBase (LinearEquiv.refl ℂ Total) (projection X)
    surjective_mfderiv_product_snd c a hc'.isPreconnected ht
  exact ⟨hz.primary, hz.primary.2.1⟩

-- Different positive exponents and a prescribed point over the same base.
-- The two total root spaces cannot be identified fiberwise in this example.
def Compared (Y : Type) [TopologicalSpace Y] [ChartedSpace Surface Y]
    [IsManifold 𝓘(ℂ, Surface) ∞ Y] : Prop :=
  ∃ (s : canonicalPower Surface Y 6) (hs : ∀ y, s.val y ≠ 0)
    (t : canonicalPower Surface Y 12) (ht : ∀ y, t.val y ≠ 0)
    (a : CanonicalRoot (n := 6) s (by decide) hs)
    (b : CanonicalRoot (n := 12) t (by decide) ht),
      Nat.card a.componentGroup = 6 ∧ Nat.card b.componentGroup = 6 ∧
      ∃ (x : a.component) (y : b.component),
        ∃! φ : a.component ≃ₘ⟮𝓘(ℂ, Surface), 𝓘(ℂ, Surface)⟯ b.component,
          (∀ z, b.componentBase (φ z) = a.componentBase z) ∧ φ x = y

example : ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace Surface X)
    (_ : IsManifold 𝓘(ℂ, Surface) ∞ X), HasTorusCover Surface X ∧ Compared X := by
  obtain ⟨X, tX, cX, mX, h₀, hk, hc, h, he⟩ :=
    (exists_surface_of_torus_order_iff 6).mpr (by decide)
  have hmem : 6 ∈ trivialDegrees Surface X :=
    (mem_trivialDegrees_iff_order_dvd _ _ _).mpr (he ▸ dvd_refl _)
  obtain ⟨f, hf, hf₀⟩ := mem_trivialDegrees_iff.mp hmem
  obtain ⟨g, hg, hg₀⟩ := mem_trivialDegrees_iff.mp (h.twelve_mem_trivialDegrees (by simp))
  let s : canonicalPower Surface X 6 := ⟨f, hf⟩
  let t : canonicalPower Surface X 12 := ⟨g, hg⟩
  let z := Classical.arbitrary X
  obtain ⟨a, ha⟩ := CanonicalRoot.surjective_base (s := s) (n := 6)
    (hn := by decide) (hs := hf₀) z
  obtain ⟨b, hb⟩ := CanonicalRoot.surjective_base (s := t) (n := 12)
    (hn := by decide) (hs := hg₀) z
  let x : a.component := ⟨a, mem_connectedComponent⟩
  let y : b.component := ⟨b, mem_connectedComponent⟩
  exact ⟨X, tX, cX, mX, h, s, hf₀, t, hg₀, a, b, a.card_componentGroup_eq_canonicalOrder.trans he,
    b.card_componentGroup_eq_canonicalOrder.trans he, x, y,
    a.existsUnique_pointedEquiv b x y (ha.trans hb.symm)⟩

end ProductFamily

-- These lattice and quotient instances must be derived from the real basis.
abbrev periods : Submodule ℤ C2 := Submodule.span ℤ (range (finBasis ℝ C2))

example : canonicalOrder C2 (AddAction.orbitRel.Quotient periods C2) = 1 :=
  canonicalOrder_translationQuotient periods

example : finrank ℂ (canonicalPower C2 (AddAction.orbitRel.Quotient periods C2) (-12)) = 1 :=
  finrank_canonicalPower_complexTorus periods (-12)

-- This is a compact connected complex surface, with nonzero constants but no top forms.
example : CompactSpace HopfSurface := inferInstance
example : ConnectedSpace HopfSurface := inferInstance
example : T2Space HopfSurface := inferInstance
example : finrank ℂ (canonicalPower C2 HopfSurface 0) = 1 :=
  finrank_canonicalPower_zero_hopfManifold (Units.mk0 (2 : ℂ) two_ne_zero)
example : canonicalPower C2 HopfSurface 1 = ⊥ :=
  canonicalPower_eq_bot_hopfSurface Nat.one_pos
example : canonicalPower C2 HopfSurface 12 = ⊥ :=
  canonicalPower_eq_bot_hopfSurface (m := 12) (by decide)
example : canonicalOrder C2 HopfSurface = 0 :=
  canonicalOrder_hopfManifold (Units.mk0 (2 : ℂ) two_ne_zero) (by simp [C2])
example : FiniteDimensional ℂ (canonicalPower C2 HopfSurface (-1)) :=
  finiteDimensional_canonicalPower _ _ _

def axis : Set C3 := {z | z.1 = 0 ∧ z.2 0 = 0}

theorem axis_charts : HasCodimTwoCharts C3 axis := by
  intro x _
  exact ⟨2, OpenPartialHomeomorph.refl C3, 0, mem_univ _, contMDiffOn_id, contMDiffOn_id,
    fun _ _ h ↦ h⟩

example {f : C3 → ℂ} (hf : ContMDiffOn 𝓘(ℂ, C3) 𝓘(ℂ) ∞ f (univ \ axis)) :
    ∃ g, ContMDiffOn 𝓘(ℂ, C3) 𝓘(ℂ) ∞ g univ ∧ EqOn g f (univ \ axis) := by
  have hc : IsClosed axis :=
    (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_eq ((continuous_apply 0).comp continuous_snd) continuous_const)
  obtain ⟨g, hg, hgf, -⟩ := axis_charts.exists_extension hc isOpen_univ hf
  exact ⟨g, hg, hgf⟩

example : jacobian (id : C2 → C2) 0 = 1 := jacobian_id _

abbrev Torus := AddAction.orbitRel.Quotient periods C2

example : kodairaDimension C2 Torus = 0 := kodairaDimension_complexTorus periods
example : firstPluricanonicalDegree C2 Torus = 1 := firstPluricanonicalDegree_complexTorus periods

example : Nonempty (Polynomial ℂ ≃ₐ[ℂ] canonicalRing C2 Torus) := by
  have := compactSpace_complexTorus periods
  exact (kodairaDimension_eq_zero_iff_polynomial C2 Torus).mp (kodairaDimension_complexTorus periods)

example : (12 : ℤ) ∈ trivialDegrees C2 Torus := by
  have := compactSpace_complexTorus periods
  apply (mem_trivialDegrees_iff_both_pos _ _ _).mpr
  simp only [finrank_canonicalPower_complexTorus, Nat.one_pos, and_self]

example : ∀ k : ℕ, 0 < k → plurigenus C2 Torus (12 * k) ≤ 1 := by
  have := compactSpace_complexTorus periods
  exact (kodairaDimension_le_zero_iff_multiples _ _ (by decide : 0 < 12)).mp
    (kodairaDimension_complexTorus periods).le

-- The same surface can be handled directly from the existence of its covering.
example : HasPuncturedCover C2 HopfSurface :=
  hasPuncturedCover_hopfManifold (Units.mk0 (2 : ℂ) two_ne_zero)

example : kodairaDimension C2 HopfSurface = ⊥ :=
  (hasPuncturedCover_hopfManifold (E := C2) (Units.mk0 (2 : ℂ) two_ne_zero)).kodairaDimension_eq_bot
    (by simp [C2])

example : canonicalRing C2 HopfSurface = ⊥ :=
  (kodairaDimension_eq_bot_iff_ring _ _).mp kodairaDimension_hopfSurface

example : firstPluricanonicalDegree C2 HopfSurface = 0 :=
  (firstPluricanonicalDegree_eq_zero_iff _ _).mpr kodairaDimension_hopfSurface

-- The Picard construction distinguishes a trivial line from one of infinite order.
example : orderOf (canonicalLine C2 Torus).picardClass = 1 := by
  rw [orderOf_canonicalLine]
  exact canonicalOrder_translationQuotient periods

example : ¬ (canonicalLine C2 HopfSurface).IsTorsion := by
  rw [isTorsion_canonicalLine_iff]
  have h : canonicalOrder C2 HopfSurface = 0 :=
    canonicalOrder_hopfManifold (Units.mk0 (2 : ℂ) two_ne_zero) (by simp [C2])
  simp [h]

-- At a nonminimal exponent the root cover need not be connected.
private def torusFrame (n : ℕ) : canonicalPower C2 Torus n :=
  ⟨_, (mem_trivialDegrees_iff.mp (mem_trivialDegrees_translationQuotient periods n)).choose_spec.1⟩

private theorem torusFrame_ne (n : ℕ) : ∀ x, (torusFrame n).val x ≠ 0 :=
  (mem_trivialDegrees_iff.mp (mem_trivialDegrees_translationQuotient periods n)).choose_spec.2

abbrev TorusRoots (n : ℕ) (hn : 0 < n) :=
  CanonicalRoot (torusFrame n) hn (torusFrame_ne n)

-- Changing a generator on a compact connected base gives isomorphic
-- component covers, even though the degree-twelve total spaces split.
private def twiceFrame : canonicalPower C2 Torus (↑(12 : ℕ)) := (2 : ℂ) • torusFrame 12

private theorem twiceFrame_ne (x : Torus) : twiceFrame.val x ≠ 0 :=
  mul_ne_zero two_ne_zero (torusFrame_ne 12 x)

example (a : TorusRoots 12 (by decide))
    (b : CanonicalRoot (n := 12) twiceFrame (by decide) twiceFrame_ne) :
    ∃ φ : a.component ≃ₘ⟮𝓘(ℂ, C2), 𝓘(ℂ, C2)⟯ b.component,
      ∀ x, b.componentBase (φ x) = a.componentBase x := by
  have := compactSpace_complexTorus periods
  exact a.exists_componentEquiv b

example (a : TorusRoots 12 (by decide)) :
    Nat.card a.linePoint.componentGroup = 1 := by
  have := compactSpace_complexTorus periods
  rw [a.linePoint.card_componentGroup_eq_orderOf, orderOf_canonicalLine]
  exact canonicalOrder_translationQuotient periods

example : Nat.card (ConnectedComponents (TorusRoots 12 (by decide))) = 12 := by
  have := compactSpace_complexTorus periods
  unfold TorusRoots Torus
  rw [CanonicalRoot.card_connectedComponents, canonicalOrder_translationQuotient,
    Nat.div_one]

example : ¬ ConnectedSpace (TorusRoots 2 (by decide)) := by
  have := compactSpace_complexTorus periods
  unfold TorusRoots Torus
  rw [CanonicalRoot.connectedSpace_iff_order, canonicalOrder_translationQuotient]
  decide

-- A fiber with a disconnected full cover uses only the component degree.
example (a : TorusRoots 12 (by decide)) (L : LineCocycle C2 Torus Bool) :
    finrank ℂ (L.pullback a.isLocalDiffeomorph_componentBase.contMDiff).sections =
      finrank ℂ (L.twist 0).sections := by
  have := compactSpace_complexTorus periods
  rw [a.finrank_componentTwistedDecomposition]
  have he := a.card_componentGroup_eq_canonicalOrder.trans
    (canonicalOrder_translationQuotient periods)
  rw [he]
  simp

-- The full cover has twelve sheets, each component has one.
example (a : TorusRoots 12 (by decide)) (y : Torus) :
    Nat.card {x : a.component // a.componentBase x = y} = 1 := by
  have := compactSpace_complexTorus periods
  exact (a.card_fiber_componentBase y).trans
    (a.card_componentGroup_eq_canonicalOrder.trans (canonicalOrder_translationQuotient periods))

example : Nat.card (deck (CanonicalRoot.base : TorusRoots 1 Nat.one_pos → Torus)) = 1 := by
  have := compactSpace_complexTorus periods
  let : ConnectedSpace (TorusRoots 1 Nat.one_pos) :=
    CanonicalRoot.connectedSpace_of_order (canonicalOrder_translationQuotient periods).symm
  exact CanonicalRoot.card_deck

example : canonicalOrder C2 (TorusRoots 12 (by decide)) = 1 :=
  CanonicalRoot.canonicalOrder_eq_one

-- Recover the minimal canonical cover as a torus by two independent criteria.
theorem coveredTorus : HasTorusCover C2 Torus :=
  (isComplexTorus_translationQuotient periods).hasTorusCover

example : IsComplexTorus C2 (TorusRoots 1 Nat.one_pos) :=
  coveredTorus.canonicalRoot_isComplexTorus (by simp [C2])
    (canonicalOrder_translationQuotient periods).symm

example : IsComplexTorus C2 (TorusRoots 1 Nat.one_pos) := by
  have := compactSpace_complexTorus periods
  let : ConnectedSpace (TorusRoots 1 Nat.one_pos) :=
    CanonicalRoot.connectedSpace_of_order (canonicalOrder_translationQuotient periods).symm
  exact (isComplexTorus_translationQuotient periods).of_compact_localDiffeomorph
    CanonicalRoot.isLocalDiffeomorph_base

example : (-12 : ℤ) ∈ trivialDegrees C2 Torus :=
  (trivialDegrees C2 Torus).neg_mem (coveredTorus.twelve_mem_trivialDegrees (by simp [C2]))

example : ¬HasTorusCover C2 HopfSurface := by
  intro h
  have hpos := h.canonicalOrder_pos
  rw [canonicalOrder_hopfManifold (Units.mk0 (2 : ℂ) two_ne_zero) (by simp [C2])] at hpos
  exact (lt_irrefl 0) hpos

-- A nontorus of order six and the obstruction at order twelve.
example : ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (ℂ × ℂ) Y)
    (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y),
    T2Space Y ∧ HasTorusCover (ℂ × ℂ) Y ∧ ¬IsComplexTorus (ℂ × ℂ) Y ∧
      canonicalOrder (ℂ × ℂ) Y = 6 ∧ plurigenus (ℂ × ℂ) Y 3 = 0 ∧
      finrank ℂ (canonicalPower (ℂ × ℂ) Y (-12)) = 1 := by
  obtain ⟨Y, tY, cY, mY, hy, _, _, h, he⟩ :=
    (exists_surface_of_torus_order_iff 6).mpr (by decide)
  refine ⟨Y, tY, cY, mY, hy, h, ?_, he, ?_, ?_⟩
  · intro ht
    have := ht.canonicalOrder_eq_one
    omega
  · rw [plurigenus, h.finrank_canonicalPower, he]
    norm_num
  · rw [h.finrank_canonicalPower, he]
    norm_num

example : ¬∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (ℂ × ℂ) Y)
    (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y),
    T2Space Y ∧ CompactSpace Y ∧ ConnectedSpace Y ∧ HasTorusCover (ℂ × ℂ) Y ∧
      canonicalOrder (ℂ × ℂ) Y = 12 := by
  rw [exists_surface_of_torus_order_iff]
  decide

example (x : Torus) : Nonempty (FundamentalGroup Torus x ≃* Multiplicative (Fin 4 → ℤ)) := by
  have h := (isComplexTorus_translationQuotient periods).fundamentalGroup x
  rw [show finrank ℂ C2 = 2 by simp [C2]] at h
  exact h

example : SimplyConnectedSpace {x : C2 // x ≠ 0} :=
  simplyConnectedSpace_punctured (by simp [C2])

example (y : HopfSurface) : Nonempty (FundamentalGroup HopfSurface y ≃* Multiplicative ℤ) :=
  fundamentalGroup_hopfManifold (Units.mk0 (2 : ℂ) two_ne_zero) (by simp) y

-- The general construction must apply to any presentation of this surface.
example (y : HopfSurface) : Group.IsVirtuallyCyclic (FundamentalGroup HopfSurface y) :=
  (hasPuncturedCover_hopfManifold (E := C2) (Units.mk0 (2 : ℂ) two_ne_zero)).isVirtuallyCyclic
    (by simp [C2]) y

example (y : HopfSurface) : ∃ f : FundamentalGroup HopfSurface y →* Multiplicative ℤ,
    Function.Surjective f ∧ Finite f.ker ∧ ∀ x, f x = 1 ↔ IsOfFinOrder x :=
  (hasPuncturedCover_hopfManifold (E := C2) (Units.mk0 (2 : ℂ) two_ne_zero)).exists_surjective_int
    (by simp [C2]) y

example (p : {x : C2 // x ≠ 0} → HopfSurface) (hc : IsCoveringMap p) (hs : Function.Surjective p)
    (hp : IsLocalDiffeomorph 𝓘(ℂ, C2) 𝓘(ℂ, C2) ∞ p) (y : HopfSurface) :
    ∃! g : deck p, Subgroup.zpowers g = ⊤ ∧ ShrinksUnitBall
      (puncturedDeckExtension hp (by simp [C2]) g) :=
  (primary_iff_existsUnique_contracting_generator hc hs hp (by simp [C2]) y).mp
    (fundamentalGroup_hopfManifold (Units.mk0 (2 : ℂ) two_ne_zero) (by simp) y)

example : ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace C2 X)
    (_ : IsManifold 𝓘(ℂ, C2) ∞ X) (π : X → HopfSurface),
    CompactSpace X ∧ HasPuncturedCover C2 X ∧ IsCoveringMap π ∧
      (∀ x, Nonempty (FundamentalGroup X x ≃* Multiplicative ℤ)) ∧
      ∃ d : ℕ, 0 < d ∧ ∀ y, Nat.card {x // π x = y} = d := by
  have h := hasPuncturedCover_hopfManifold (E := C2) (Units.mk0 (2 : ℂ) two_ne_zero)
  obtain ⟨X, t, c, m, π, _, hK, _, hX, hg, hπ, _, hd⟩ :=
    h.exists_primary_cover (by simp [C2])
  exact ⟨X, t, c, m, π, hK, hX, hπ.isCoveringMap, hg, hd⟩

-- The map in the first Hurewicz theorem takes values in Mathlib's
-- singular homology with the indicated coefficient module.
example (x : Torus) :
    Group.IsAbelianization (hurewicz x : FundamentalGroup Torus x →*
      Multiplicative (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        Singular.integerCoefficients.{0}).obj (TopCat.of Torus))) :=
  isAbelianization_hurewicz x

example (x : Torus) (γ : FundamentalGroup Torus x) :
    FirstHomology.map (ContinuousMap.id Torus) (hurewicz x γ).toAdd = (hurewicz x γ).toAdd :=
  FirstHomology.map_id _

example : Nonempty (FirstHomology Torus ≃+ (Fin 4 → ℤ)) := by
  have h := (isComplexTorus_translationQuotient periods).firstHomology
  rw [show finrank ℂ C2 = 2 by simp [C2]] at h
  exact h

example : firstBettiNumber Torus = 4 :=
  (isComplexTorus_translationQuotient periods).firstBettiNumber_surface (by simp [C2])

example : Nonempty (FirstHomology HopfSurface ≃+ ℤ) :=
  firstHomology_hopfManifold (Units.mk0 (2 : ℂ) two_ne_zero) (by simp)

example : firstBettiNumber HopfSurface = 1 :=
  (hasPuncturedCover_hopfManifold (E := C2) (Units.mk0 (2 : ℂ) two_ne_zero)).firstBettiNumber_eq
    (by simp [C2])

example : firstBettiNumber {x : C2 // x ≠ 0} = 0 := by
  have := simplyConnectedSpace_punctured (E := C2) (by simp [C2])
  exact firstBettiNumber_eq_zero_of_simplyConnected _

example : IsClassVII C2 HopfSurface :=
  (hasPuncturedCover_hopfManifold (E := C2) (Units.mk0 (2 : ℂ) two_ne_zero)).isClassVII
    (by simp [C2])

example : ¬IsBiellipticSurface C2 Torus := by
  have h := isComplexTorus_translationQuotient periods
  exact fun hb ↦ (h.hasTorusCover.isBiellipticSurface_iff (by simp [C2])).mp hb h

-- The degree-six surface has an elliptic bundle and homology not annihilated by three.
example : ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (ℂ × ℂ) Y)
    (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y), HasTorusCover (ℂ × ℂ) Y ∧
      IsBiellipticSurface (ℂ × ℂ) Y ∧ HasEllipticBundle (ℂ × ℂ) Y ∧
      firstBettiNumber Y = 2 ∧ canonicalOrder (ℂ × ℂ) Y = 6 ∧
      ¬∀ x : FirstHomology Y, 3 • x = 0 := by
  obtain ⟨Y, tY, cY, mY, hy, hk, hc, h, he⟩ :=
    (exists_surface_of_torus_order_iff 6).mpr (by decide)
  have hb := (h.isBiellipticSurface_iff_order (by simp [finrank_prod])).mpr (by omega)
  refine ⟨Y, tY, cY, mY, h, hb, hb.2.2, hb.2.1, he, fun h₃ ↦ ?_⟩
  have hd := canonicalOrder_dvd_of_annihilates_firstHomology _ _ h.canonicalOrder_pos
    (k := 3) h₃
  rw [he] at hd
  exact (by decide : ¬6 ∣ (3 : ℕ)) hd

-- A nontrivial line and an actual cyclic quotient in the exact order.
-- The square of an order-six canonical class has order three.
example : ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (ℂ × ℂ) Y)
    (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y), HasTorusCover (ℂ × ℂ) Y ∧
    ∃ L : LineCocycle (ℂ × ℂ) Y Y, L.IsTorsion ∧ ¬ L.IsTrivial ∧
      orderOf L.picardClass = 3 ∧
      ∃ χ : FirstHomology Y →+ ZMod 3, Function.Surjective χ := by
  obtain ⟨Y, tY, cY, mY, hy, hk, hc, h, he⟩ :=
    (exists_surface_of_torus_order_iff 6).mpr (by decide)
  let L := (canonicalLine (ℂ × ℂ) Y).power 2
  have ho : orderOf L.picardClass = 3 := by
    unfold L
    rw [LineCocycle.picardClass_power, show (2 : ℤ) = ↑(2 : ℕ) from rfl,
      zpow_natCast, orderOf_pow', orderOf_canonicalLine, he]
    all_goals decide
  have ht : L.IsTorsion := L.isTorsion_iff_isOfFinOrder.mpr
    (orderOf_pos_iff.mp (ho.symm ▸ (by decide : 0 < 3)))
  refine ⟨Y, tY, cY, mY, h, L, ht, ?_, ho, ?_⟩
  · rw [L.isTrivial_iff_orderOf_eq_one, ho]
    decide
  · have hχ := ht.exists_firstHomology_zmod
    rw [ho] at hχ
    exact hχ

-- Vanishing of integral first homology yields a frame for any torsion line.
example {ι : Type*} (L : LineCocycle ℂ ℂ ι) (h : L.IsTorsion) :
    ∃ t : L.sections, ∀ x, t.val x ≠ 0 := by
  let := subsingleton_firstHomology_of_simplyConnected ℂ
  exact h.isTrivial_of_subsingleton_firstHomology

-- Apply the general bundle theory to a realized surface of order four.
example : ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (ℂ × ℂ) Y)
    (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y), IsBiellipticSurface (ℂ × ℂ) Y ∧
      canonicalOrder (ℂ × ℂ) Y = 4 ∧
      (∃ (B F : Submodule ℤ ℂ) (_ : DiscreteTopology B) (_ : DiscreteTopology F)
        (_ : IsZLattice ℝ F) (f : Y → EllipticQuotient B) (t : EllipticCoordinates (ℂ × ℂ) B F f),
        IsCoveringMap t.proj ∧ Function.Surjective t.proj ∧ orderOf t.linearCharacter = 4) ∧
      ∀ y : Y, Group.IsVirtuallyNilpotent (FundamentalGroup Y y) ∧
        ¬Group.IsVirtuallyCyclic (FundamentalGroup Y y) := by
  obtain ⟨Y, tY, cY, mY, _, hb, he⟩ := (exists_bielliptic_of_torus_order_iff 4).mpr (by decide)
  have := hb.1.hausdorff
  refine ⟨Y, tY, cY, mY, hb, he, ?_, fun y ↦ (hb.2.2.fundamentalGroup y).2⟩
  have := hb.1.compact
  have := hb.1.connected
  obtain ⟨B, F, _, _, _, _, f, hf⟩ := hb.2.2
  obtain ⟨t⟩ := hf.nonempty_ellipticCoordinates
  exact ⟨B, F, _, _, _, f, t, t.quotient.isCoveringMap, t.surjective,
    (t.canonicalOrder_eq hb.1.dimension).symm.trans he⟩

-- The bundle criterion rules out order twelve without a torus cover.
example : ¬∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (ℂ × ℂ) Y)
    (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y),
    IsBiellipticSurface (ℂ × ℂ) Y ∧ canonicalOrder (ℂ × ℂ) Y = 12 :=
  mt (exists_bielliptic_of_order_iff 12).mp (by decide)

example : ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (ℂ × ℂ) Y)
    (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y), IsBiellipticSurface (ℂ × ℂ) Y ∧
    kodairaDimension (ℂ × ℂ) Y = 0 ∧
    finrank ℂ (canonicalPower (ℂ × ℂ) Y (-12)) = 1 ∧
    finrank ℂ (canonicalPower (ℂ × ℂ) Y 4) = 0 := by
  obtain ⟨Y, t, c, m, h, hd⟩ := (exists_bielliptic_of_order_iff 3).mpr (by decide)
  refine ⟨Y, t, c, m, h, h.kodairaDimension_eq_zero, ?_, ?_⟩ <;>
    rw [h.finrank_canonicalPower, hd] <;> norm_num

example : ¬HasEllipticBundle C2 HopfSurface := by
  intro h
  have hb := h.firstBettiNumber_cases
  rw [firstBettiNumber_hopfManifold (Units.mk0 (2 : ℂ) two_ne_zero) (by simp)] at hb
  norm_num at hb

-- The kernel is computed from the elliptic bundle alone.
example : ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (ℂ × ℂ) Y)
    (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y), IsBiellipticSurface (ℂ × ℂ) Y ∧
    ∀ y : Y, ∃ χ : FundamentalGroup Y y →* rootsOfUnity (canonicalOrder (ℂ × ℂ) Y) ℂ,
      Function.Surjective χ ∧ χ.ker.index = 6 ∧
      Nonempty (χ.ker ≃* Multiplicative (Fin 4 → ℤ)) := by
  obtain ⟨Y, t, c, m, h, he⟩ := (exists_bielliptic_of_order_iff 6).mpr (by decide)
  refine ⟨Y, t, c, m, h, fun y ↦ ?_⟩
  obtain ⟨χ, hχ, hi, hk⟩ := h.exists_lattice_kernel y
  exact ⟨χ, hχ, hi.trans he, hk⟩

-- First Betti number one alone does not characterize a secondary Kodaira surface.
example : ¬IsSecondaryKodairaSurface C2 HopfSurface := by
  intro h
  have hk := h.kodairaDimension_eq_zero
  rw [kodairaDimension_hopfSurface] at hk
  simp at hk

-- The presentation on the universal cover gives the four exact secondary orders.
example : ¬∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (ℂ × ℂ) Y)
    (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y),
    IsSecondaryKodairaSurface (ℂ × ℂ) Y ∧ canonicalOrder (ℂ × ℂ) Y = 12 :=
  mt (exists_secondary_of_order_iff 12).mp (by decide)

example : ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (ℂ × ℂ) Y)
    (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y), IsSecondaryKodairaSurface (ℂ × ℂ) Y ∧
    firstBettiNumber Y = 1 ∧ canonicalOrder (ℂ × ℂ) Y = 6 ∧
    finrank ℂ (canonicalPower (ℂ × ℂ) Y (-12)) = 1 ∧
    finrank ℂ (canonicalPower (ℂ × ℂ) Y 3) = 0 := by
  obtain ⟨Y, t, c, m, h, hd⟩ := (exists_secondary_of_order_iff 6).mpr (by decide)
  refine ⟨Y, t, c, m, h, h.firstBettiNumber_eq_one, hd, ?_, ?_⟩ <;>
    rw [h.finrank_canonicalPower, hd] <;> norm_num

-- Integral torsion can have arbitrary positive order in the primary case.
example (m : ℕ) (hm : 0 < m) :
    IsPrimaryKodairaSurface (ℂ × ℂ) (squareShear m).Surface ∧
    firstBettiNumber (squareShear m).Surface = 3 ∧
    Nonempty (FirstHomology (squareShear m).Surface ≃+ (Fin 3 → ℤ) × ZMod m) :=
  ⟨squareShear_primary hm, (squareShear_primary hm).2.1, squareShear_firstHomology m⟩

-- The criterion detects both the rank-three obstruction and the exact degree.
example (m : ℕ) (hm : 0 < m) : ¬HasTorusCover (ℂ × ℂ) (squareShear m).Surface := by
  have h := squareShear_primary hm
  have := h.1.hausdorff
  exact fun ht ↦ (h.2.2.hasTorusCover_iff h.1.dimension).mp ht h.2.1

example : ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (ℂ × ℂ) Y)
    (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y), IsBiellipticSurface (ℂ × ℂ) Y ∧
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (ℂ × ℂ) X)
      (π : X → Y), IsComplexTorus (ℂ × ℂ) X ∧ IsCoveringMap π ∧
        IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ π ∧
        ∀ y, Nat.card {x : X // π x = y} = 4 := by
  obtain ⟨Y, t, c, m, h, hd⟩ := (exists_bielliptic_of_order_iff 4).mpr (by decide)
  have := h.1.hausdorff
  obtain ⟨X, t', c', _, π, _, ht, hp, _, hg, hπ, _⟩ :=
    h.hasTorusCover.exists_cyclic_torus_cover h.1.dimension
  exact ⟨Y, t, c, m, h, X, t', c', π, ht, hp, hg, fun y ↦ (hπ y).trans hd⟩

-- A quadratic offset permits half-integral shear coefficients on the square lattice.
def quadraticPeriods : KodairaData where
  base := squareLattice
  fiber := squareLattice
  c := 1 / 2
  q u := -(u : ℂ) ^ 2 / 4
  integral u v := by
    have h := (squareShear 1).integral _ u.property _ v.property
    change (1 : ℕ) * ((u : ℂ).re : ℂ) * (v : ℂ) ∈ squareLattice at h
    rw [Submodule.coe_add]
    convert h using 1
    rw [Complex.re_eq_add_conj]
    simp only [Nat.cast_one, Complex.star_def]
    ring

example : IsPrimaryKodairaSurface (ℂ × ℂ) quadraticPeriods.Surface :=
  quadraticPeriods.primary_iff.mpr (by change (1 / 2 : ℂ) ≠ 0; norm_num)

example : ∃ (d : KodairaData) (p : ℂ × ℂ → (squareShear 5).Surface),
    d.c ≠ 0 ∧ d.IsPresentation (ℂ × ℂ) p :=
  (squareShear_primary (by decide : 0 < 5)).exists_affine_presentation

example : ∃ d : KodairaData, d.c = 0 ∧ IsComplexTorus (ℂ × ℂ) d.Surface := by
  let d : KodairaData := ⟨squareLattice, squareLattice, 0, fun _ ↦ 0, by simp⟩
  exact ⟨d, rfl, d.torus_iff.mpr rfl⟩

-- A rank-one map on a primary surface has elliptic image.
example : ∃ f : quadraticPeriods.Surface → quadraticPeriods.Surface,
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ f ∧ ¬Function.Surjective f ∧
      IsEmbeddedEllipticCurve (ℂ × ℂ) (range f) := by
  let A : AffineFiberMap := ⟨0, 0, 0, 1, 0⟩
  have hm : A.MapsPeriods quadraticPeriods quadraticPeriods := by
    refine ⟨by simp [A], fun g ↦ ⟨quadraticPeriods.vertical g.u, ?_, ?_⟩⟩
    · simp [A, KodairaData.vertical]
    · simp [A, KodairaData.vertical]
  have hp := quadraticPeriods.presentation
  obtain ⟨f, ⟨hf, he⟩, _⟩ := hp.descend hp hm
  let p := quadraticPeriods.proj
  have hj (z w : ℂ) : f (p (z, w)) = p (0, z) := by
    simpa only [Function.comp_apply, AffineFiberMap.apply, A, zero_mul, one_mul, zero_add,
      add_zero] using (congrFun he (z, w)).symm
  have hk := quadraticPeriods.primary_iff.mpr (by change (1 / 2 : ℂ) ≠ 0; norm_num)
  have hn : ¬Function.Surjective f := by
    intro h
    apply hk.idCover.not_surjective_vertical hp 0
    intro y
    obtain ⟨⟨z, w⟩, hzw⟩ := (h.comp hp.surjective) y
    exact ⟨z, (hj z w).symm.trans hzw⟩
  have hd : f (p (1 / 2, 0)) ≠ f (p (0, 0)) := by
    have h₀ : (1 / 2 : ℂ) ∉ squareLattice := by
      simpa using mt (div_mem_squareLattice_iff (k := 1) (n := 2) (by decide)).mp (by decide)
    rw [hj, hj]
    intro h
    have hh := (hp.vertical_eq_iff _ _ _).mp h
    rw [sub_zero] at hh
    exact h₀ hh
  have hS : IsKodairaSurface (ℂ × ℂ) quadraticPeriods.Surface := .inl hk
  exact ⟨f, hf, hn, hS.isEmbeddedEllipticCurve_of_not_surjective hS hf hn hd⟩

-- All three noncyclic types occur. The translation period is constrained.
example : Nonempty (BiellipticData 2 2) ∧ Nonempty (BiellipticData 3 3) ∧
    Nonempty (BiellipticData 4 2) := by
  exact ⟨BiellipticType.nonempty (by unfold BiellipticType; decide),
    BiellipticType.nonempty (by unfold BiellipticType; decide),
    BiellipticType.nonempty (by unfold BiellipticType; decide)⟩

example : IsEmpty (BiellipticData 6 2) :=
  ⟨fun d ↦ (by unfold BiellipticType; decide : ¬ BiellipticType 6 2) d.admissible⟩

-- The product cover can have twice the canonical degree.
example : ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (ℂ × ℂ) Y)
    (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y) (d : BiellipticData 4 2) (π : d.Product → Y),
    IsBiellipticSurface (ℂ × ℂ) Y ∧ d.IsPresentation (ℂ × ℂ) π ∧
    canonicalOrder (ℂ × ℂ) Y = 4 ∧ IsCoveringMap π ∧
    (∀ y, Nat.card {x // π x = y} = 8) ∧
    Nonempty (Multiplicative (ZMod 4 × ZMod 2) ≃* deck π) :=
  (exists_bielliptic_product_iff 4 2).mpr (by unfold BiellipticType; decide)

-- The cyclic action of order two gives noncyclic torsion in integral homology.
example : ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (ℂ × ℂ) Y)
    (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y), IsBiellipticSurface (ℂ × ℂ) Y ∧
    Nonempty (FirstHomology Y ≃+ (Fin 2 → ℤ) × (ZMod 2 × ZMod 2)) := by
  obtain ⟨Y, t, c, i, d, π, h, hp, _⟩ :=
    (exists_bielliptic_product_iff 2 1).mpr (by unfold BiellipticType; decide)
  exact ⟨Y, t, c, i, h, hp.firstHomology_two_one rfl rfl⟩

-- The extra translation can kill all the torsion.
example : ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (ℂ × ℂ) Y)
    (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y), IsBiellipticSurface (ℂ × ℂ) Y ∧
    biellipticOrders (ℂ × ℂ) Y = (4, 2) ∧
    Nonempty (FirstHomology Y ≃+ (Fin 2 → ℤ) × ZMod 1) := by
  obtain ⟨Y, t, c, i, d, π, h, hp, _⟩ :=
    (exists_bielliptic_product_iff 4 2).mpr (by unfold BiellipticType; decide)
  have := h.1.hausdorff
  exact ⟨Y, t, c, i, h, hp.biellipticOrders_eq (by simp [finrank_prod]),
    hp.firstHomology_cyclic_torsion (by decide)⟩

-- Equal canonical orders do not suffice for homotopy equivalence.
example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace C2 X] [ChartedSpace C2 Y]
    [IsManifold 𝓘(ℂ, C2) ∞ X] [IsManifold 𝓘(ℂ, C2) ∞ Y]
    (h : IsBiellipticSurface C2 X) (k : IsBiellipticSurface C2 Y)
    (hx : biellipticOrders C2 X = (2, 1)) (hy : biellipticOrders C2 Y = (2, 2)) :
    IsEmpty (ContinuousMap.HomotopyEquiv X Y) :=
  ⟨fun e ↦ (by decide : (2, 1) ≠ ((2, 2) : ℕ × ℕ))
    (hx.symm.trans ((h.orders_eq_of_homotopyEquiv k e).trans hy))⟩

-- A nonempty family of compact class VII surfaces with vanishing negative powers.
example : ∃ d : InoueMData, IsClassVII (ℂ × ℂ) d.Surface ∧
    canonicalPower (ℂ × ℂ) d.Surface (-12) = ⊥ ∧
    ∀ y : d.Surface, Group.IsSolvable (FundamentalGroup d.Surface y) ∧
      ¬Group.IsVirtuallyNilpotent (FundamentalGroup d.Surface y) := by
  obtain ⟨d, _⟩ := InoueMData.exists_cubic
  exact ⟨d, d.isClassVII, d.cover.canonicalPower_eq_bot d.surface.dimension (by decide),
    d.cover.fundamentalGroup⟩

-- The original four generators suffice. The matrix data do not assume compactness.
example (d : InoueMatrix) : IsQuotientCoveringMap d.data.proj (Subgroup.closure d.generators) ∧
    IsCompactComplexSurface (ℂ × ℂ) d.data.Surface ∧ firstBettiNumber d.data.Surface = 1 :=
  ⟨d.quotient, d.data.surface, d.data.firstBettiNumber_eq_one⟩

-- Both signs of the exponent vanish also on connected finite covers.
example (d : InoueMData) {X : Type*} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [PathConnectedSpace X] [CompactSpace X]
    {π : X → d.Surface} (hd : IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ π)
    (hc : IsCoveringMap π) (hf : ∀ y, Finite {x // π x = y}) :
    firstBettiNumber X = 1 ∧ ∀ m : ℤ, m ≠ 0 → canonicalPower (ℂ × ℂ) X m = ⊥ :=
  ⟨d.firstBettiNumber_cover hc hf, fun _ hm ↦
    (d.cover.of_finiteCovering hd hc hf).canonicalPower_eq_bot (by simp [finrank_prod]) hm⟩

-- All three types occur with the stated integral and spectral inputs.
example : ∃ d : InoueMatrix, IsInoueSurface (ℂ × ℂ) d.data.Surface := by
  obtain ⟨d, _⟩ := InoueMatrix.exists_cubic
  exact ⟨d, d.isInoueSurface⟩

example (p : Fin 2 → ℤ) (r : ℤ) (hr : r ≠ 0) (t : ℂ) :
    ∃ d : InoueNMatrix, d.N.det = 1 ∧ d.t = t ∧ d.p = p ∧ d.r = r ∧
      IsInoueSurface (ℂ × ℂ) d.Surface ∧ canonicalPower (ℂ × ℂ) d.Surface 12 = ⊥ := by
  let d := InoueNMatrix.positiveExample p r hr t
  exact ⟨d, by norm_num [d, InoueNMatrix.positiveExample, Matrix.det_fin_two], rfl, rfl, rfl,
    d.isInoueSurface, d.isInoueSurface.canonicalPower_eq_bot (by decide)⟩

example : ∃ d : InoueNMatrix, d.N.det = -1 ∧ d.t = 0 ∧ IsClassVII (ℂ × ℂ) d.Surface ∧
    canonicalPower (ℂ × ℂ) d.Surface (-12) = ⊥ := by
  let d := InoueNMatrix.negativeExample ![1, 0] 2 (by decide)
  exact ⟨d, by norm_num [d, InoueNMatrix.negativeExample, Matrix.det_fin_two], rfl,
    d.isInoueSurface.isClassVII, d.isInoueSurface.canonicalPower_eq_bot (by decide)⟩

-- No normality assumption is needed on a compact unramified cover.
example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace C2 X] [ChartedSpace C2 Y] [IsManifold 𝓘(ℂ, C2) ∞ X]
    (hx : IsCompactComplexSurface C2 X) (hy : IsInoueSurface C2 Y)
    {π : X → Y} (hd : IsLocalDiffeomorph 𝓘(ℂ, C2) 𝓘(ℂ, C2) ∞ π) (x : X) :
    IsClassVII C2 X ∧ ¬Group.IsVirtuallyNilpotent (FundamentalGroup X x) ∧
      ∀ m : ℤ, m ≠ 0 → canonicalPower C2 X m = ⊥ := by
  have := hx.compact
  obtain ⟨hc, hg⟩ := hy.compact_cover hx hd
  exact ⟨hc, (hg.fundamentalGroup x).2, fun _ hm ↦ hg.canonicalPower_eq_bot hx.dimension hm⟩

-- The two central offsets enter the torsion relations, even when the matrix is fixed.
example (t u : ℂ) :
    let d := InoueNMatrix.centralExample 1 t
    let e := InoueNMatrix.centralExample 0 u
    d.N = e.N ∧ d.r = e.r ∧
      Nonempty (FirstHomology d.Surface ≃+ ℤ × ZMod 4 × ZMod 2) ∧
      Nonempty (FirstHomology e.Surface ≃+ ℤ × ZMod 2 × ZMod 2 × ZMod 2) ∧
      IsEmpty (ContinuousMap.HomotopyEquiv d.Surface e.Surface) :=
  ⟨rfl, rfl, InoueNMatrix.firstHomology_one t, InoueNMatrix.firstHomology_zero u,
    InoueNMatrix.central_not_homotopy_equivalent t u⟩

-- A negative determinant can also give a cyclic torsion group of order four.
example :
    let d := InoueNMatrix.negativeCentralExample
    d.N.det = -1 ∧ d.r = 2 ∧
      Nonempty (FirstHomology d.Surface ≃+ ℤ × ZMod 4) ∧
      IsEmpty (FirstHomology d.Surface ≃+ ℤ × ZMod 2 × ZMod 2) :=
  ⟨by norm_num [InoueNMatrix.negativeCentralExample, InoueNMatrix.negativeExample,
    Matrix.det_fin_two], rfl, InoueNMatrix.negative_firstHomology, InoueNMatrix.negative_not_split⟩

example (d : InoueMatrix) :
    Finite d.data.Coinvariants ∧
      Nonempty (AddCommGroup.torsion (FirstHomology d.data.Surface) ≃+ d.data.Coinvariants) :=
  ⟨inferInstance, d.data.torsion⟩

-- Raising the generator to the twelfth power stays within the translation family.
example (d : InoueMatrix) :
    (d.b ^ 12).im ≠ 0 ∧ ∃ π : (d.power 12 (by decide)).data.Surface → d.data.Surface,
      IsCoveringMap π ∧ ∀ y, Nat.card {x // π x = y} = 12 := by
  obtain ⟨π, _, _, hc, hf, _⟩ := d.exists_power_cover 12 (by decide) d.quotient
    (isLocalDiffeomorph_orbitProjection d.data.extension.group)
  exact ⟨d.nonreal_pow (by decide), π, hc.isCoveringMap, hf⟩

-- The negative example has an actual unramified double cover of positive type.
example :
    let d := InoueNMatrix.negativeCentralExample
    ∃ (e : InoueNMatrix) (π : e.Surface → d.Surface), e.N.det = 1 ∧ e.t = 0 ∧
      IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ π ∧
      (∀ y, Nat.card {x // π x = y} = 2) ∧ Nonempty (deck π ≃* Multiplicative (ZMod 2)) := by
  let d := InoueNMatrix.negativeCentralExample
  obtain ⟨e, π, _, h, ht, _, _, _, hd, _, hn, hg⟩ := d.exists_positive_double_cover (by
    norm_num [d, InoueNMatrix.negativeCentralExample, InoueNMatrix.negativeExample,
      Matrix.det_fin_two])
  exact ⟨e, π, h, ht, hd, hn, hg⟩

section InoueFamilies

open scoped ComplexGeometry.InouePlus

open LineCocycle CategoryTheory in
-- Construct the direct image from the dimension of the section space.
-- The parameter varies in the defining translation of the surfaces.
example (P : InouePlus) :
    ∃ A : LineCocycle ℂ ℂ ℂ, Nonempty (A.moduleSheaf ≅
      (holomorphicPushforward P.parameter_holomorphic).obj
        (trivial ((ℂ × ℂ) × ℂ) P.Total).moduleSheaf) := by
  let e := LinearEquiv.refl ℂ ((ℂ × ℂ) × ℂ)
  apply exists_directImageLine_of_proper_submersion e P.parameter_holomorphic
    P.parameter_proper P.parameter_surjective_mfderiv
  intro b
  let C := regularFiberAtlas e P.parameter_holomorphic b (fun x _ ↦ P.parameter_surjective_mfderiv x)
  let := C.chartedSpace
  let := C.isManifold
  let : CompactSpace ↥(P.parameter ⁻¹' {b}) :=
    isCompact_iff_compactSpace.mp (P.parameter_proper.isCompact_preimage isCompact_singleton)
  let := isConnected_iff_connectedSpace.mp (P.connected_fiber b)
  exact (isTrivial_trivial (ℂ × ℂ) ↥(P.parameter ⁻¹' {b})).finrank_eq_one

-- The parameter changes the vertical translation in the expanding generator.
example (p : Fin 2 → ℤ) (r : ℤ) (hr : r ≠ 0) :
    ∃ P : InouePlus, P.d.p = p ∧ P.d.r = r ∧
      IsProperMap P.parameter ∧ Manifold.IsSubmersion 𝓘(ℂ, (ℂ × ℂ) × ℂ) 𝓘(ℂ, ℂ) ∞ P.parameter ∧
      ∀ u : ℂ, (P.atParam u).t = u ∧ IsConnected (P.parameter ⁻¹' {u}) ∧
        IsInoueSurface (ℂ × ℂ) (P.atParam u).Surface := by
  let P : InouePlus := ⟨InoueNMatrix.positiveExample p r hr 0, by
    norm_num [InoueNMatrix.positiveExample, Matrix.det_fin_two]⟩
  exact ⟨P, rfl, rfl, P.parameter_proper, P.parameter_submersion, fun u ↦
    ⟨rfl, P.connected_fiber u, (P.proper_family.2.2.2.2 u).1⟩⟩

-- The pullback is a submersion even over a critical point of the parameter map.
example (P : InouePlus) :
    ∃ hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ (fun u : ℂ ↦ u * u),
      IsProperMap (P.toBase hf) ∧
      Manifold.IsSubmersion 𝓘(ℂ, (ℂ × ℂ) × ℂ) 𝓘(ℂ, ℂ) ∞ (P.toBase hf) ∧
      Nonempty (deck (P.coverMap hf) ≃* P.d.extension.group) := by
  refine ⟨contMDiff_id.mul contMDiff_id, ?_⟩
  exact ⟨P.toBase_proper _, P.toBase_submersion _, (P.universal_cover _).2.2.1⟩

-- The same real character is nonzero on every fiber and zero on all punctured discs.
example (P : InouePlus) (b : ℂ) (f : C(UpperDisc.disc, P.Total))
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, (ℂ × ℂ) × ℂ) ∞ f) :
    P.familyCover.logPeriod.comp (FirstHomology.map f) = 0 ∧
      ∃ a : FirstHomology (P.parameter ⁻¹' {b}), 0 < P.familyCover.logPeriod
        (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ :
          C(P.parameter ⁻¹' {b}, P.Total)) a) :=
  ⟨P.familyCover.logPeriod_zero_disc f hf, P.familyCover.logPeriod_positive_on_fiber b⟩

example (P : InouePlus) {f : ℂ → ℂ} (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ f) :
    (P.pullbackCover hf).logPeriod ≠ 0 :=
  (P.pullbackCover hf).logPeriod_ne_zero

-- A constant family of type M uses the same construction.
example (d : InoueMData) : ∃ L : FirstHomology (d.Surface × ℂ) →+ ℝ, L ≠ 0 := by
  have h := IsUpperFamilyCover.product 𝓘(ℂ, ℂ × ℂ) ℂ d.extension.expanding
    d.quotient (isLocalDiffeomorph_orbitProjection d.extension.group)
  exact ⟨_, h.logPeriod_ne_zero⟩

-- No simple connectivity assumption on the base, including an actual punctured disc.
example (P : InouePlus) (f : UpperDisc.disc → ℂ)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ f) :
    0 < firstBettiNumber (P.Pullback hf) := by
  have := UpperDisc.disc.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  exact (P.pullbackCover hf).isLocallyUpperFamily.firstBettiNumber_pos

example (P : InouePlus) :
    P.familyCover.logPeriod = P.familyCover.isLocallyUpperFamily.logPeriod :=
  P.familyCover.logPeriod_eq_local

-- Different covering models may be used over the members of the open cover.
example {B X : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ, ℂ) ∞ B]
    [ConnectedSpace B] [TopologicalSpace X] [ChartedSpace C3 X] (π : C(X, B))
    (h : ∀ b : B, ∃ U : TopologicalSpace.Opens B, b ∈ U ∧
      ∃ p : InouePlane × U → UpperPatch.preimage π U,
        IsUpperFamilyCover 𝓘(ℂ, C3) (UpperPatch.projection π U) p) :
    ∃ L : FirstHomology X →+ ℝ, L ≠ 0 ∧
      (∀ b : B, ∃ a : FirstHomology (π ⁻¹' {b}), 0 < L (FirstHomology.map
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(π ⁻¹' {b}, X)) a)) ∧
      ∀ f : C(UpperDisc.disc, X), ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, C3) ∞ f →
        L.comp (FirstHomology.map f) = 0 := by
  have hπ := isLocallyUpperFamily_iff.mpr h
  have := hπ.pathConnected
  exact ⟨_, hπ.logPeriod_ne_zero, hπ.logPeriod_positive_on_fiber, hπ.logPeriod_zero_disc⟩

end InoueFamilies

-- The only nonconstant maps of Inoue surfaces are unramified finite coverings.
example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace C2 X] [ChartedSpace C2 Y]
    (hx : IsInoueSurface C2 X) (hy : IsInoueSurface C2 Y)
    {f : X → Y} (hf : ContMDiff 𝓘(ℂ, C2) 𝓘(ℂ, C2) ∞ f) {x z : X} (hn : f x ≠ f z) :
    Function.Surjective f ∧ IsCoveringMap f ∧ ∀ y, Finite {x // f x = y} := by
  obtain ⟨hs, _, hc, hcard⟩ := hx.finiteCovering_of_nonconstant hy hf (by
    rintro ⟨y, hy'⟩
    exact hn ((hy' x).trans (hy' z).symm))
  exact ⟨hs, hc, hcard⟩

-- The positive double cover cannot be reversed by any nonconstant holomorphic map.
example (d : InoueNMatrix) (hm : d.N.det = -1) :
    ∃ (e : InoueNMatrix) (π : e.Surface → d.Surface), e.N.det = 1 ∧
      IsCoveringMap π ∧ (∀ y, Nat.card {x // π x = y} = 2) ∧
      ∀ f : d.Surface → e.Surface, ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ f →
        ∃ y, ∀ x, f x = y := by
  obtain ⟨e, π, _, he, _, _, _, _, _, hc, hcard, _⟩ := d.exists_positive_double_cover hm
  exact ⟨e, π, he, hc.isCoveringMap, hcard, fun _ ↦ d.constant_of_negative_positive e hm he⟩

example (d : InoueMatrix) (e : InoueNMatrix) :
    IsEmpty (d.data.Surface ≃ₘ⟮𝓘(ℂ, ℂ × ℂ), 𝓘(ℂ, ℂ × ℂ)⟯ e.Surface) := by
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨y, hy⟩ := d.constant_to_shear e f.contMDiff
  have := d.presentation.nontrivial
  obtain ⟨x, z, h⟩ := exists_pair_ne d.data.Surface
  exact h (f.injective ((hy x).trans (hy z).symm))

example (d : InoueMatrix) :
    let H := d.data.extension.group
    let N := Subgroup.normalizer (H : Set UpperAffine)
    Nonempty ((N ⧸ H.subgroupOf N) ≃* biholomorphismGroup (ℂ × ℂ) d.data.Surface) ∧
      Group.IsSolvable (biholomorphismGroup (ℂ × ℂ) d.data.Surface) :=
  ⟨⟨d.presentation.automorphismEquiv⟩, d.isInoueSurface.solvable_biholomorphismGroup⟩

-- The deleted fiber is singular at the origin and has a multiple component.
example : HasConnectedTrace {z : ℂ × ℂ | z.1 ^ 2 * z.2 ≠ 0} := by
  let f : ℂ × ℂ → ℂ := fun z ↦ z.1 ^ 2 * z.2
  have hf : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) ∞ f :=
    (show ContDiff ℂ ∞ f by unfold f; fun_prop).contMDiff
  have hn : ¬ ∀ x y, f x = f y := by
    intro h
    simpa [f] using h (0, 0) (1, 1)
  exact hasConnectedTrace_compl_fibers hf hn (isClosed_singleton (x := (0 : ℂ)))
    (subsingleton_singleton.isDiscrete)

-- Both signs of the canonical degree are allowed on a noncompact manifold.
example {X : Type} [TopologicalSpace X] [ChartedSpace C2 X]
    [IsManifold 𝓘(ℂ, C2) ∞ X] [ConnectedSpace X]
    {m : ℤ} (s : canonicalPower C2 X m) (hs : s ≠ 0) :
    IsPathConnected {x | s.val x ≠ 0} :=
  isPathConnected_nonzero_canonicalPower s.property (fun h ↦ hs (Subtype.ext h))

-- Extension restricts to the original character on integral first homology.
example {X : Type} [TopologicalSpace X] [ChartedSpace C3 X] [PathConnectedSpace X]
    {U : TopologicalSpace.Opens X} [LocallyPathConnectedSpace U] [PathConnectedSpace U]
    (h : IsSmoothHypersurfaceComplement 𝓘(ℂ, C3) C2 U) (D : UpperAtlas 𝓘(ℂ, C3) U) :
    ∃ M : FirstHomology X →+ ℝ, HasPeriodPotential M ∧
        M.comp (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X))) = D.logPeriod :=
  h.exists_extension_logPeriod D

-- The three closed strata can have dimensions zero, one and two.
example {X B : Type} [TopologicalSpace X] [ChartedSpace C3 X] [ConnectedSpace X]
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ, ℂ) ∞ B]
    {Y : TopologicalSpace.Opens X} {Z : TopologicalSpace.Opens Y}
    {U : TopologicalSpace.Opens Z} (π : C(U, B))
    (h₁ : IsComplexSubmanifoldComplement 𝓘(ℂ, C3) (EuclideanSpace ℂ (Fin 3)) (Fin 0 → ℂ) Y)
    (h₂ : IsComplexSubmanifoldComplement 𝓘(ℂ, C3) C2 ℂ Z)
    (hd : IsSmoothHypersurfaceComplement 𝓘(ℂ, C3) C2 U)
    (hb : firstBettiNumber X = 0) : ¬ IsLocallyUpperFamily 𝓘(ℂ, C3) π := by
  intro h
  exact (h.firstBettiNumber_pos_of_strata hd h₂ (by simp [C2]) h₁ (by simp)).ne' hb

namespace AnalyticPeriods

open TopologicalSpace

def saddle (z : ℂ × ℂ) := z.1 ^ 2 * z.2

theorem holo : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) ∞ saddle :=
  (show ContDiff ℂ ∞ saddle by unfold saddle; fun_prop).contMDiff

abbrev U := fiberTube holo.continuous PuncturedLine.base

theorem complement : IsAnalyticComplement (ℂ × ℂ) ℂ U := by
  apply isAnalyticComplement_fiberTube holo
  change IsDiscrete (({0}ᶜ : Set ℂ)ᶜ)
  rw [compl_compl]
  exact subsingleton_singleton.isDiscrete

-- The singular fiber has two branches, one with multiplicity two.
-- As the ambient space is contractible, the extended character is zero.
example (L : FirstHomology U →+ ℝ) (hp : HasPeriodPotential L)
    (hd : ZeroOnPuncturedDiscs 𝓘(ℂ, ℂ × ℂ) L) : L = 0 := by
  have hn : (U : Set (ℂ × ℂ)).Nonempty := ⟨(1, 1), show saddle (1, 1) ≠ 0 by simp [saddle]⟩
  obtain ⟨M, _, he⟩ := complement.exists_extension hn hp hd
  have := subsingleton_firstHomology_of_simplyConnected (ℂ × ℂ)
  rw [← he]
  ext z
  exact (congrArg M (Subsingleton.elim _ 0)).trans (map_zero M)

-- A vector-valued equation and torsion target are allowed.
example {X : Type} [TopologicalSpace X] [ChartedSpace C3 X] [ConnectedSpace X]
    {W : Opens X} (ha : IsAnalyticComplement C3 C2 W) (hw : (W : Set X).Nonempty) :
    Function.Injective (fun M : FirstHomology X →+ ZMod 12 ↦
      M.comp (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(W, X)))) :=
  ha.injective_restriction hw _

-- The period is evaluated on the original fibers, without choosing strata.
example {X B : Type} [TopologicalSpace X] [ChartedSpace C3 X] [ConnectedSpace X]
    [IsManifold 𝓘(ℂ, C3) ∞ X] [TopologicalSpace B] [T1Space B] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ, ℂ) ∞ B] {p : X → B} (hp : ContMDiff 𝓘(ℂ, C3) 𝓘(ℂ, ℂ) ∞ p)
    (V : Opens B) (hn : (V : Set B).Nonempty) (hd : ((V : Set B)ᶜ).Finite)
    (h : IsLocallyUpperFamily 𝓘(ℂ, C3)
      (⟨tubeProjection hp.continuous V, continuous_tubeProjection _ _⟩ :
        C(fiberTube hp.continuous V, V))) :
    ∃ M : FirstHomology X →+ ℝ, ∀ b ∈ V, ∃ a : FirstHomology (p ⁻¹' {b}),
      0 < M (FirstHomology.map
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(p ⁻¹' {b}, X)) a) := by
  obtain ⟨M, _, _, he⟩ := h.exists_positive_period_of_fibers hp hd.isDiscrete hn
  exact ⟨M, he⟩

end AnalyticPeriods

-- Permuting a list preserves the degree. Rounding can lose strict positivity.
example : orbifoldDegree 0 [6, 2, 3] = 0 := by norm_num [orbifoldDegree]
example : orbifoldDegree 2 [4, 4, 4, 4] = 3 := by norm_num [orbifoldDegree]
example : roundedOrbifoldDegree 0 [2, 3, 7] 12 = 0 := by norm_num [roundedOrbifoldDegree]
example : 0 < orbifoldDegree 0 [2, 3, 7] := by norm_num [orbifoldDegree]
example : roundedOrbifoldDegree 0 [2, 3, 5] 12 < 0 := by norm_num [roundedOrbifoldDegree]
example : roundedOrbifoldDegree 0 [2, 3, 6] 5 < 0 := by norm_num [roundedOrbifoldDegree]
example : roundedOrbifoldDegree 0 [2, 3, 6] 12 = 0 := by norm_num [roundedOrbifoldDegree]

namespace ProjectiveLine

open RiemannSphere CurveDivisor LineCocycle Function.locallyFinsuppWithin
open scoped ComplexGeometry.RiemannSphere Classical

section

attribute [local instance] productCharts isManifold_product

private theorem connected_projection (Y : Type) [TopologicalSpace Y] [ConnectedSpace Y]
    (b : RiemannSphere) : IsConnected ((Prod.snd : Y × RiemannSphere → RiemannSphere) ⁻¹' {b}) := by
  convert (isConnected_univ (α := Y)).prod (isConnected_singleton (x := b)) using 1
  ext x
  simp

-- On a compact threefold no evaluation or divisor is specified.
-- All plurigenera use the same base line. The correction is zero.
example :
    ∃ A : LineCocycle ℂ RiemannSphere RiemannSphere, ∀ k : ℕ,
      plurigenus (C2 × ℂ) (Torus × RiemannSphere) k = finrank ℂ (A.power k).sections := by
  let := compactSpace_complexTorus periods
  let e := LinearEquiv.refl ℂ (C2 × ℂ)
  have hp' : ContMDiff 𝓘(ℂ, C2 × ℂ) 𝓘(ℂ) ∞ (Prod.snd : Torus × RiemannSphere → RiemannSphere) :=
    contMDiff_product_snd
  have hd := fun (x : Torus × RiemannSphere) ↦
    surjective_mfderiv_product_snd (F := C2) (D := ℂ) x
  obtain ⟨A, _, Q, _, _, _, _, hQ, h⟩ := exists_canonical_directImage_formula e hp'
    isProperMap_snd_of_compactSpace Set.finite_empty
    (fun _ _ x _ ↦ hd x) (fun b _ ↦ connected_projection Torus b)
    (fun b _ ↦ (fiberOrder_product_snd b).trans (canonicalOrder_translationQuotient periods))
  have hzero : Q = 0 := by
    ext b
    exact hQ b (notMem_empty b)
  subst Q
  refine ⟨A, fun k ↦ (h k).2.trans ?_⟩
  obtain ⟨i⟩ := (picardClass_eq_iff (roundedLine A 0 k) (A.power k)).mp (by
    rw [picardClass_roundedLine_zero, picardClass_power, zpow_natCast])
  exact i.finrank_eq

-- Fiber order six and an exponent of twelve, with one marked value.
example : ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (ℂ × ℂ) Y)
    (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y), canonicalOrder (ℂ × ℂ) Y = 6 ∧
    ∃ (A : LineCocycle ℂ RiemannSphere RiemannSphere)
      (Q : Function.locallyFinsupp RiemannSphere ℚ),
      (∀ b, b ≠ infinity → Q b = 0) ∧ ∀ k : ℕ,
        plurigenus ((ℂ × ℂ) × ℂ) (Y × RiemannSphere) (12 * k) =
          finrank ℂ (roundedLine A Q k).sections := by
  obtain ⟨Y, tY, cY, mY, h₀, hk, hc, _, he⟩ := (exists_surface_of_torus_order_iff 6).mpr (by decide)
  let e := LinearEquiv.refl ℂ ((ℂ × ℂ) × ℂ)
  have hp' : ContMDiff 𝓘(ℂ, (ℂ × ℂ) × ℂ) 𝓘(ℂ) ∞
      (Prod.snd : Y × RiemannSphere → RiemannSphere) := contMDiff_product_snd
  have hd := fun (x : Y × RiemannSphere) ↦ surjective_mfderiv_product_snd (F := ℂ × ℂ) (D := ℂ) x
  obtain ⟨A, _, Q, _, _, _, _, hQ, h⟩ := exists_canonicalPower_directImage_formula e hp'
    isProperMap_snd_of_compactSpace (finite_singleton infinity) (fun _ _ x _ ↦ hd x)
    (fun b _ ↦ connected_projection Y b) 12 (fun b _ ↦ by
      change fiberOrder e hp' hd b ∣ 12
      rw [fiberOrder_product_snd, he]
      decide)
  exact ⟨Y, tY, cY, mY, he, A, Q, hQ, fun k ↦ (h k).2⟩

-- Identify the base line with the sixth canonical power, of degree −12.
-- Every positive plurigenus vanishes even though the fiber order is six.
example : ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (ℂ × ℂ) Y)
    (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y), canonicalOrder (ℂ × ℂ) Y = 6 ∧
    (∀ m : ℕ, 0 < m → plurigenus ((ℂ × ℂ) × ℂ) (Y × RiemannSphere) m = 0) ∧
    kodairaDimension ((ℂ × ℂ) × ℂ) (Y × RiemannSphere) = ⊥ ∧
    canonicalOrder ((ℂ × ℂ) × ℂ) (Y × RiemannSphere) = 0 := by
  obtain ⟨Y, tY, cY, mY, h₀, hk, hc, _, he⟩ := (exists_surface_of_torus_order_iff 6).mpr (by decide)
  let e := LinearEquiv.refl ℂ ((ℂ × ℂ) × ℂ)
  have hp' : ContMDiff 𝓘(ℂ, (ℂ × ℂ) × ℂ) 𝓘(ℂ) ∞
      (Prod.snd : Y × RiemannSphere → RiemannSphere) := contMDiff_product_snd
  have hd := fun (x : Y × RiemannSphere) ↦ surjective_mfderiv_product_snd (F := ℂ × ℂ) (D := ℂ) x
  obtain ⟨A, φ, Q, _, _, hQ, h, _, hkod, hord⟩ := exists_canonicalOrder_of_fiberOrder e hp'
    isProperMap_snd_of_compactSpace Set.finite_empty (fun _ _ x _ ↦ hd x)
    (fun b _ ↦ connected_projection Y b) (by decide : 0 < 6) (fun b _ ↦ by
      change fiberOrder e hp' hd b = 6
      rw [fiberOrder_product_snd, he])
  have hz : Q = 0 := by
    ext b
    exact hQ b (notMem_empty b)
  obtain ⟨ψ⟩ := canonicalPower_product_directImage (F := ℂ × ℂ) (Y := Y) RiemannSphere
    (m := (6 : ℕ)) (by rw [he])
  have hdeg : A.degree = -12 := by
    rw [degree_eq_of_picardClass (directImage_picardClass_eq hp' φ ψ), degree_power,
      RiemannSphere.degree_canonicalLine]
    norm_num
  have hn : rationalDegree Q A.degree < 0 := by
    rw [hz, hdeg]
    norm_num [rationalDegree]
  have ht : orderOf (clearedLine A Q).picardClass = 0 := by
    refine orderOf_eq_zero_iff.mpr fun hfin ↦ hn.ne ?_
    exact (degree_clearedLine_zero_iff A Q).mp
      ((clearedLine A Q).isTorsion_iff_isOfFinOrder.mpr hfin).degree_eq_zero
  refine ⟨Y, tY, cY, mY, he, ?_, by simpa [hn] using hkod, by simpa [ht] using hord⟩
  intro m hm
  rw [h]
  split_ifs with hdiv
  · apply finrank_roundedLine_of_neg A Q _ hn
    exact Nat.div_pos (Nat.le_of_dvd hm hdiv) (by decide)
  · rfl

-- With exact order six the same geometry controls all degrees.
example : ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (ℂ × ℂ) Y)
    (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y), canonicalOrder (ℂ × ℂ) Y = 6 ∧
    ∃ n : ℤ, ∀ m : ℕ, plurigenus ((ℂ × ℂ) × ℂ) (Y × RiemannSphere) m =
      if 6 ∣ m then (((m / 6 : ℕ) : ℤ) * n + 1).toNat else 0 := by
  obtain ⟨Y, tY, cY, mY, h₀, hk, hc, _, he⟩ := (exists_surface_of_torus_order_iff 6).mpr (by decide)
  let e := LinearEquiv.refl ℂ ((ℂ × ℂ) × ℂ)
  have hp' : ContMDiff 𝓘(ℂ, (ℂ × ℂ) × ℂ) 𝓘(ℂ) ∞
      (Prod.snd : Y × RiemannSphere → RiemannSphere) := contMDiff_product_snd
  have hd := fun (x : Y × RiemannSphere) ↦ surjective_mfderiv_product_snd (F := ℂ × ℂ) (D := ℂ) x
  obtain ⟨A, _, Q, _, _, hQ, h, _, _⟩ := exists_plurigenus_of_fiberOrder e hp'
    isProperMap_snd_of_compactSpace Set.finite_empty (fun _ _ x _ ↦ hd x)
    (fun b _ ↦ connected_projection Y b) (by decide : 0 < 6) (fun b _ ↦ by
      change fiberOrder e hp' hd b = 6
      rw [fiberOrder_product_snd, he])
  have hz : Q = 0 := by
    ext b
    exact hQ b (notMem_empty b)
  subst Q
  refine ⟨Y, tY, cY, mY, he, A.degree, fun m ↦ ?_⟩
  rw [h, RiemannSphere.finrank_roundedLine]
  simp [roundedDegree]

end

section

open Filter
open scoped Topology

-- The scalar at infinity can be reset freely. The divisor of dz
-- still has a double pole there and no other zeros or poles.
private def dz (c : ℂ) (x : RiemannSphere) : ℂ := x.elim c (fun _ ↦ 1)

private theorem dz_order (c : ℂ) :
    (canonicalLine ℂ RiemannSphere).HasMeromorphicDivisor (dz c)
      (single infinity (-2 : ℤ)) := by
  intro b
  refine curveMeromorphicOrderAt_eq_iff.mpr ?_
  induction b using OnePoint.rec with
  | infty =>
      refine ⟨fun _ ↦ -1, contMDiffAt_const, by norm_num, ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (atInfinity.open_source.mem_nhds
        (show infinity ∈ atInfinity.source by simp)), self_mem_nhdsWithin] with x hx hne
      induction x using OnePoint.rec with
      | infty => exact (hne rfl).elim
      | coe z =>
          have hz : z ≠ 0 := by simpa using hx
          change transition ℂ (↑z : RiemannSphere) infinity ↑z * dz c ↑z =
            curveParameter infinity ↑z ^ single infinity (-2 : ℤ) infinity * (-1)
          rw [transition_infinity z hz]
          norm_num [dz, curveParameter, single_apply]
  | coe a =>
      refine ⟨fun _ ↦ 1, contMDiffAt_const, one_ne_zero, ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (affine.open_source.mem_nhds
        (show (↑a : RiemannSphere) ∈ affine.source by simp [affine]))] with x hx
      induction x using OnePoint.rec with
      | infty => simp [affine] at hx
      | coe z =>
          simp [canonicalLine, coeff, transition_affine, dz, single_apply]

example (c : ℂ) :
    ∃! e : (line (single infinity (-2 : ℤ))).Iso (canonicalLine ℂ RiemannSphere),
      ∀ b, e.hom.val =ᶠ[𝓝[≠] b] dz c := (dz_order c).existsUnique_iso

-- A single permitted pole at infinity does not suffice for dz.
example (c : ℂ) :
    ¬ ∃! s : (line (single infinity (-1 : ℤ))).Hom (canonicalLine ℂ RiemannSphere),
      EqOn s.val (dz c) (regularSet (single infinity (-1 : ℤ))) := by
  intro h
  have hb := ((existsUnique_hom_iff _ _ _).mp h).2 infinity |>.2
  rw [((dz_order c) infinity).2] at hb
  have ht : ((-1 : ℤ) : WithTop ℤ) ≤ ((-2 : ℤ) : WithTop ℤ) := by
    simpa [single_apply] using hb
  exact (by decide : ¬ (-1 : ℤ) ≤ -2) (WithTop.coe_le_coe.mp ht)

-- A pole outside the open set imposes no condition.
example (U : TopologicalSpace.Opens ℂ) :
    (∃! s : (line (single (0 : ℂ) (1 : ℤ))).sectionsOn U, ∀ x : U,
        single (0 : ℂ) (1 : ℤ) x.val = 0 → s.val x = (x.val * (x.val - 1))⁻¹) ↔
      (1 : ℂ) ∉ U := by
  let f := fun z : ℂ ↦ (z * (z - 1))⁻¹
  have hp (a z : ℂ) : curveParameter a z = z - a := by rfl
  rw [existsUnique_sectionOn_iff _ U f]
  constructor
  · intro h hU
    have h₁ := (h.2 1 hU).2
    have he : CurveMeromorphicAt f 1 ∧ curveMeromorphicOrderAt f 1 = ((-1 : ℤ) : WithTop ℤ) := by
      refine curveMeromorphicOrderAt_eq_iff.mpr ⟨fun z ↦ z⁻¹, contMDiffAt_id.inv₀ one_ne_zero,
        by simp, ?_⟩
      filter_upwards [] with z
      simp [f, hp, mul_comm]
    rw [he.2] at h₁
    have ht : ((0 : ℤ) : WithTop ℤ) ≤ ((-1 : ℤ) : WithTop ℤ) := by simpa [single_apply] using h₁
    exact (by decide : ¬ (0 : ℤ) ≤ -1) (WithTop.coe_le_coe.mp ht)
  · intro hU
    have hr (b : ℂ) (hb : b ∈ U) (h : single (0 : ℂ) (1 : ℤ) b = 0) :
        ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f b := by
      have h₀ : b ≠ 0 := by rintro rfl; simp at h
      have h₁ : b ≠ 1 := fun e ↦ hU (e ▸ hb)
      exact (contMDiffAt_id.mul (contMDiffAt_id.sub contMDiffAt_const)).inv₀
        (mul_ne_zero h₀ (sub_ne_zero.mpr h₁))
    refine ⟨hr, fun b hb ↦ curveMeromorphicAt_pole_iff.mpr ?_⟩
    by_cases he : b = 0
    · subst b
      refine ⟨fun z ↦ (z - 1)⁻¹, (contMDiffAt_id.sub contMDiffAt_const).inv₀ (by simp), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hn : z ≠ 0 := hz
      simp [hp, f, hn, mul_comm]
    · have hz : single (0 : ℂ) (1 : ℤ) b = 0 := by simp [single_apply, he]
      exact ⟨f, hr b hb hz, by simp [hz]⟩

-- A function with a single simple pole and no zero cannot exist.
example : ¬ ∃ f : RiemannSphere → ℂ, ∀ b, CurveMeromorphicAt f b ∧
    curveMeromorphicOrderAt f b = (single infinity (-1 : ℤ) b : WithTop ℤ) := by
  rintro ⟨f, hf⟩
  have h := CurveDivisor.degree_of_principal (D := single infinity (-1 : ℤ)) hf
  rw [degree_single] at h
  norm_num at h

end

-- Recover the original transitions on the hyperplane bundle, including
-- overlaps meeting the chart at infinity.
example {i j x : RiemannSphere} (hi : x ∈ hyperplane.domain i) (hj : x ∈ hyperplane.domain j) :
    hyperplane.frameCover.line.factor i j x = hyperplane.factor i j x :=
  hyperplane.frameCover_factor hi hj

open Opposite in
example {i : RiemannSphere} {U : TopologicalSpace.Opens RiemannSphere}
    (h : U ≤ hyperplane.domain i) :
    (show hyperplane.sectionsOn U from hyperplane.frameCover.moduleIso.hom.val.app (op U)
      (hyperplane.frameCover.line.localFrame (i := i) h)) = hyperplane.localFrame h :=
  hyperplane.frameCover.moduleIso_hom_localFrame (i := i) h

-- One line and two sections, one exposing the zero at infinity.
example : IsPointSection (pointSection infinity) infinity ∧
    (pointSection (↑(0 : ℂ))).val infinity ≠ 0 :=
  ⟨pointSection_isPointSection _, (pointSection_ne_zero_iff _ _).mpr
    (OnePoint.coe_ne_infty (0 : ℂ)).symm⟩

-- A signed divisor gives three sections and admits exactly one
-- independent differential after the canonical twist.
def D : Function.locallyFinsupp RiemannSphere ℤ :=
  single (↑(0 : ℂ) : RiemannSphere) (-3) + single infinity 5

example : finrank ℂ (CurveDivisor.line D).sections = 3 := by
  rw [divisor_finrank, D, map_add, degree_single, degree_single]
  decide

example : finrank ℂ ((canonicalLine ℂ RiemannSphere).tensor (CurveDivisor.line D)).sections = 1 := by
  rw [finrank_canonical_tensor_divisor, D, map_add, degree_single, degree_single]
  decide

example : finrank ℂ (hyperplane.power (-1)).sections = 0 :=
  hyperplane_finrank_power (-1)

example : kodairaDimension ℂ RiemannSphere = ⊥ := sphere_kodairaDimension

-- Here the degree is zero. The least common denominator is three.
def thirds : Function.locallyFinsupp RiemannSphere ℚ :=
  single (↑(0 : ℂ) : RiemannSphere) (1 / 3) + single infinity (2 / 3)

theorem support_thirds :
    thirds.finite_support.toFinset = {(↑(0 : ℂ) : RiemannSphere), infinity} := by
  ext x
  rw [Set.Finite.mem_toFinset, Function.mem_support]
  by_cases hx : x = (↑(0 : ℂ) : RiemannSphere)
  · subst x
    norm_num [thirds, single_apply, infinity]
  by_cases hi : x = infinity
  · subst x
    norm_num [thirds, single_apply, infinity]
  simp [thirds, hx, hi]

theorem thirds_degree : rationalDegree thirds (-1) = 0 := by
  rw [rationalDegree, support_thirds]
  norm_num [thirds, single_apply, infinity]

theorem thirds_denominator : commonDenominator thirds = 3 := by
  rw [commonDenominator, support_thirds, Finset.lcm_insert, Finset.lcm_singleton]
  simp [thirds, infinity]
  have hden : (2 / 3 : ℚ).den = 3 := by
    apply Int.ofNat_injective
    simpa using Rat.den_div_eq_of_coprime (a := 2) (b := 3) (by decide) (by decide)
  rw [hden]
  exact Nat.dvd_antisymm (lcm_dvd dvd_rfl dvd_rfl) (dvd_lcm_left _ _)

example (k : ℕ) :
    (roundedDegree thirds (-1) k + 1).toNat = if 3 ∣ k then 1 else 0 := by
  rw [roundedDimension_of_zero _ _ _ thirds_degree, thirds_denominator]

-- The identity family has a genuine marked fiber. The divisor and its
-- regular point supply the component data without an assumed ratio.
def split : ℂ ≃ₗ[ℂ] (Fin 0 → ℂ) × ℂ :=
  LinearEquiv.ofFinrankEq _ _ (by simp)

theorem hp : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (id : RiemannSphere → RiemannSphere) :=
  contMDiff_id

theorem ho : IsOpenMap (id : RiemannSphere → RiemannSphere) :=
  (Homeomorph.refl _).isOpenMap

theorem connected (b : RiemannSphere) (_ : ∀ x, id x = b →
    Function.Surjective (mfderiv 𝓘(ℂ) 𝓘(ℂ) id x)) :
    IsPreconnected (id ⁻¹' {b}) := isPreconnected_singleton

theorem regular (b : RiemannSphere) (_ : infinityDivisor b ≠ 0) :
    ∃ x, id x = b ∧ Function.Surjective (mfderiv 𝓘(ℂ) 𝓘(ℂ) id x) := by
  refine ⟨b, rfl, ?_⟩
  rw [mfderiv_id]
  exact Function.surjective_id

abbrev L := hyperplane.pullback hp
def u : L.sections := hyperplane.pullbackSections hp (pointSection infinity)
def q (b : RiemannSphere) : ℚ := infinityDivisor b

theorem proportional (b : RiemannSphere) : HasProportionalFiberAt hp u b (q b) :=
  hasProportionalFiberAt_pullback split hp infinityDivisor infinityDivisor_nonneg regular b

theorem r (b : RiemannSphere) : HasFiberRatioAt hp u b (q b) :=
  (proportional b).hasFiberRatioAt

example : ∀ x, (floorRemainder ho isProperMap_id.isClosedMap Function.surjective_id r
    (commonDenominator (ratioDivisor ho isProperMap_id.isClosedMap
      Function.surjective_id r))).val x ≠ 0 :=
  (floorRemainder_commonDenominator_iff ho isProperMap_id.isClosedMap
    Function.surjective_id r).mpr proportional

def A := hyperplane.power (-3)

theorem degree_A : A.picardClass = hyperplane.picardClass ^ (-3 : ℤ) :=
  hyperplane.picardClass_power _

theorem formula : (canonicalLine ℂ RiemannSphere).picardClass =
    (A.pullback hp).picardClass * L.picardClass := by
  change (canonicalLine ℂ RiemannSphere).picardClass =
    A.picardClass * hyperplane.picardClass
  rw [canonical_picardClass, degree_A]
  exact zpow_add_one hyperplane.picardClass (-3 : ℤ)

-- The point at infinity contributes multiplicity k even though the
-- canonical line itself has no positive-degree sections.
theorem floor_infinity (k : ℕ) :
    floorDivisor ho isProperMap_id.isClosedMap Function.surjective_id r k infinity = k := by
  rw [floorDivisor_apply]
  simp [q, infinityDivisor, single_apply]

example (k : ℕ) (hk : 0 < k) :
    (roundedDegree (ratioDivisor ho isProperMap_id.isClosedMap Function.surjective_id r)
      (-3) k + 1).toNat = 0 := by
  rw [← plurigenus_eq_roundedDegree hp ho Function.surjective_id isProperMap_id
    connected r A formula degree_A k, sphere_plurigenus, ite_eq_right hk.ne']

open CategoryTheory

-- The identity family distinguishes the adjunction from invertibility.
-- The identity multiplier gives the canonical direct image.
abbrev Omega := canonicalLine ℂ RiemannSphere

def unitMap : (Omega.pullback hp).Hom Omega := Hom.identity Omega

theorem unitRatio (b : RiemannSphere) : HasFiberRatioAt hp unitMap b 0 :=
  .inl ⟨rfl, fun _ _ ↦ one_ne_zero⟩

theorem unitIso : CategoryTheory.IsIso (directMap hp unitMap) := by
  exact (isIso_directMap_iff_fiberRatio_lt_one hp ho Function.surjective_id
    isProperMap_id connected (q := fun _ ↦ 0) unitRatio).mpr (fun _ ↦ zero_lt_one)

-- Even the negative signed powers have a nonzero restriction from
-- some tube, with no choice of an ambient global generator.
example (b : RiemannSphere) (m : ℤ) :
    ∃ (W : TopologicalSpace.Opens RiemannSphere) (hb : b ∈ W)
      (s : canonicalPower ℂ (fiberTube hp.continuous W) m),
      fiberRestrictionFromTube split hp
        (fun x ↦ by rw [mfderiv_id]; exact Function.surjective_id) ⟨b, hb⟩ m s ≠ 0 := by
  let φ := (Omega.power m).curvePullbackDirectImageIso hp ho Function.surjective_id
    isProperMap_id connected
  exact exists_nonzero_fiberRestrictionFromTube_of_directImage split hp _ φ b

-- Recover the direct image on all powers from the isomorphism at k = 1.
example (k : ℕ) :
    Nonempty (((Omega.power k).tensor (CurveDivisor.line 0)).moduleSheaf ≅
        (holomorphicPushforward hp).obj (Omega.power k).moduleSheaf) := by
  let _ := unitIso
  let φ := CategoryTheory.asIso (directMap hp unitMap)
  have h : ∀ b, HasFiberRatioAt hp (evaluationHom hp φ.hom) b 0 := by
    intro b
    change HasFiberRatioAt hp (evaluationHom hp (directMap hp unitMap)) b 0
    rw [evaluationHom_directMap]
    exact unitRatio b
  have hD : floorDivisor ho isProperMap_id.isClosedMap Function.surjective_id
      (q := fun _ ↦ 0) h k = 0 := by
    ext b
    simp [floorDivisor_apply]
  rw [← hD]
  exact ⟨canonicalImageIsoOfEvaluation hp ho Function.surjective_id
    isProperMap_id connected φ (q := fun _ ↦ 0) h k⟩

-- With the marked point retained, the same canonical line has a different
-- tensor decomposition. A full fiber prevents this particular comparison
-- from identifying the base line with the direct image.
example : ∃ φ : ((A.pullback hp).tensor L).Iso Omega,
    ¬ CategoryTheory.IsIso (directMap hp
      (show (A.pullback hp).Hom Omega from φ.toHomLine.sectionsEquiv u)) := by
  have hK : ((A.pullback hp).tensor L).picardClass = Omega.picardClass := by
    rw [picardClass_tensor, ← formula]
  obtain ⟨φ⟩ := (picardClass_eq_iff _ _).mp hK
  refine ⟨φ, fun hφ ↦ ?_⟩
  have ht := (isIso_directMap_tensor_iff hp ho Function.surjective_id
    isProperMap_id connected φ r).mp hφ infinity
  simp [q, infinityDivisor, single_apply] at ht

-- Global sections need not map onto the fiber of the canonical line.
example : (canonicalLine ℂ RiemannSphere).sections = ⊥ ∧
    CategoryTheory.Epi ((canonicalLine ℂ RiemannSphere).pointEvaluation infinity) := by
  refine ⟨sections_eq_bot_of_degree_neg ?_, epi_pointEvaluation _ _⟩
  rw [RiemannSphere.degree_canonicalLine]
  norm_num

-- The missing dimension occurs in first cohomology.
example : finrank ℂ ((canonicalLine ℂ RiemannSphere).cohomology 1) =
    curveGenus RiemannSphere + 1 := by
  have h := (canonicalLine ℂ RiemannSphere).riemannRoch
  rw [finrank_eq_degree_add_one, RiemannSphere.degree_canonicalLine] at h
  omega

-- Signed multiplicities affect the degree even at the same point.
example (a b : RiemannSphere) :
    (degreeEquiv (line (3 • CurveDivisor.point a - 2 • CurveDivisor.point b)).picardClass).toAdd =
      (1 : ℤ) := by
  rw [degreeEquiv_apply, degree_divisor, map_sub, map_nsmul, map_nsmul, degree_point, degree_point]
  norm_num

-- No presentation or choice of exponent is needed as input.
example {ι : Type*} (A : LineCocycle ℂ RiemannSphere ι) :
    Nonempty (A.Iso (hyperplane.power A.degree)) := by
  rw [← picardClass_eq_iff, picardClass_power]
  exact RiemannSphere.picardClass_eq_pow_degree A

-- The period computed on the base works independently of any fibration.
def inversePoint := hyperplane.power (-1)

theorem cleared_thirds : (clearedLine inversePoint thirds).IsTrivial := by
  apply (isTrivial_clearedLine_iff _ _).mpr
  rw [inversePoint, degree_power, degree_hyperplane, mul_one]
  exact thirds_degree

example (k : ℕ) :
    finrank ℂ (roundedLine inversePoint thirds k).sections =
      if 3 ∣ k then 1 else 0 := by
  have ht : (clearedLine inversePoint thirds).IsTorsion :=
    ⟨1, Nat.one_pos, by simpa using cleared_thirds⟩
  rw [finrank_roundedLine_of_torsion _ _ _ ht, (picardClass_eq_one_iff _).mpr cleared_thirds,
    orderOf_one, mul_one, thirds_denominator]

example : roundingLoss thirds 2 infinity = 1 := by
  have h := roundingLoss_apply thirds 2 infinity
  rw [thirds_denominator] at h
  norm_num [thirds, single_apply, infinity] at h
  exact_mod_cast h

-- The same correction produces all three degree ranges.
example (k : ℕ) (hk : 0 < k) :
    finrank ℂ (roundedLine (canonicalLine ℂ RiemannSphere) thirds k).sections = 0 := by
  apply finrank_roundedLine_of_neg _ _ _ _ hk
  rw [RiemannSphere.degree_canonicalLine, rationalDegree, support_thirds]
  norm_num [thirds, single_apply, infinity]

example : finrank ℂ (clearedLine (trivial ℂ RiemannSphere) thirds).sections = 4 := by
  rw [finrank_eq_degree_add_one, clearedLine, degree_roundedLine, thirds_denominator,
    (isTrivial_trivial ℂ RiemannSphere).degree_eq_zero, roundedDegree, support_thirds]
  norm_num [thirds, single_apply, infinity]

end ProjectiveLine

namespace EllipticFamily

open LineCocycle CurveDivisor

-- The bundle projection has positive-dimensional fibers. The canonical
-- frame gives the vertical section and all ratios are zero.
theorem primary_plurigenera {Y : Type} [TopologicalSpace Y] [ChartedSpace (ℂ × ℂ) Y]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y]
    (hY : IsPrimaryKodairaSurface (ℂ × ℂ) Y) (k : ℕ) : plurigenus (ℂ × ℂ) Y k = 1 := by
  have := hY.1.hausdorff
  have := hY.1.compact
  have := hY.1.connected
  obtain ⟨P, F, _, _, _, _, p, hp⟩ := hY.2.2
  have := compactSpace_complexTorus P
  have : ConnectedSpace (EllipticQuotient P) := hp.2.1.connectedSpace hp.1.continuous
  have hpr : IsProperMap p := hp.1.continuous.isProperMap
  have hK := (isTrivial_canonicalLine_power_iff (ℂ × ℂ) Y 1).mpr
    ((canonicalOrder_eq_one_iff _ _).mp hY.canonicalOrder_eq_one)
  rw [power_one] at hK
  obtain ⟨s, hs⟩ := hK
  have h (b : EllipticQuotient P) : HasFiberRatioAt hp.1 s b 0 :=
    .inl ⟨rfl, fun x _ ↦ hs x⟩
  let A := trivial ℂ (EllipticQuotient P)
  let Q := ratioDivisor hp.isOpenMap hpr.isClosedMap hp.2.1 (q := fun _ ↦ 0) h
  have formula : (canonicalLine (ℂ × ℂ) Y).picardClass =
      (A.pullback hp.1).picardClass * (canonicalLine (ℂ × ℂ) Y).picardClass := by
    rw [← PicardGroup.pullback_picardClass hp.1, (picardClass_eq_one_iff A).mpr
      (isTrivial_trivial _ _), map_one, one_mul]
  have hQ : Q = 0 := by
    ext b
    rfl
  have hC : (clearedLine A Q).IsTrivial := by
    apply (picardClass_eq_one_iff _).mp
    rw [hQ, picardClass_clearedLine_zero]
    exact (picardClass_eq_one_iff A).mpr (isTrivial_trivial _ _)
  have ht : (clearedLine A Q).IsTorsion := ⟨1, Nat.one_pos, by simpa using hC⟩
  have he := plurigenus_of_torsion_clearedLine hp.1
    hp.isOpenMap hp.2.1 hpr (fun b _ ↦ hp.isPreconnected_fiber b)
    (q := fun _ ↦ 0) h A formula ht k
  change plurigenus (ℂ × ℂ) Y k =
    if commonDenominator Q * orderOf (clearedLine A Q).picardClass ∣ k then 1 else 0 at he
  rw [(isTrivial_iff_orderOf_eq_one _).mp hC, hQ] at he
  simpa using he

example (k : ℕ) : plurigenus (ℂ × ℂ) (squareShear 5).Surface k = 1 :=
  primary_plurigenera (squareShear_primary (by decide : 0 < 5)) k

end EllipticFamily

-- The subset is just a point. Start with one chosen root there, without a
-- frame of the line, and contract the plane by a real homotopy.
example {ι : Type*} (L : LineCocycle ℂ ℂ ι)
    (s : (L.power 12).sections) (hs : ∀ z, s.val z ≠ 0) :
    ∃ t : L.sections, (∀ z, t.val z ≠ 0) ∧ ∀ z, t.val z ^ 12 = s.val z := by
  have hp : IsCoveringMap (id : ℂ → ℂ) := by
    apply isCoveringMap_of_constant_card (d := 1) (Homeomorph.refl ℂ).isLocalHomeomorph
      Nat.one_pos
    intro z
    change Nat.card {x : ℂ // x = z} = 1
    exact Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun x y ↦ Subtype.ext (x.property.trans y.property.symm)⟩, ⟨z, rfl⟩⟩
  let H : C(unitInterval × ℂ, ℂ) :=
    ⟨fun x ↦ (1 - (x.1 : ℝ)) • x.2, by fun_prop⟩
  obtain ⟨r, hr⟩ := LineCocycle.Root.surjective_base (s := s)
    (hn := show 0 < 12 from by decide) (hs := hs) (0 : ℂ)
  refine LineCocycle.Root.exists_frame_root_of_deformation (S := {0}) hp H
    (by intro z; simp [H]) (by intro z; simp [H]) (fun _ ↦ r) continuous_const ?_
  intro x
  exact hr.trans (show x.val = (0 : ℂ) from x.property).symm

section DiscPaths

open scoped unitInterval
open Metric

-- The first two weights cancel in the zeroth moment. The second
-- determinant still detects both points.
example :
    (momentMatrix ({1, -1} : Finset ℂ) id 1).det = 0 ∧
    (momentMatrix ({1, -1} : Finset ℂ) id 2).det ≠ 0 := by
  norm_num [Matrix.det_fin_one, Matrix.det_fin_two, momentMatrix]

-- The defining equation has no simple roots, even away from the
-- collision. A chosen square root at the terminal point lifts backwards.
example {p : unitInterval → ℂ} (hp : Continuous p) (h₀ : p 0 = 0) (h₁ : p 1 = 1)
    (hn : ∀ t, t ≠ 0 → p t ≠ 0) (hb : ∀ t, ‖p t‖ < 4) :
    ∃ g : Path (0 : ℂ) (-1), ∀ t, (g t) ^ 2 = p t := by
  let F : ℂ × ℂ → ℂ := fun q ↦ (q.2 ^ 2 - q.1) ^ 2
  have hF (q : ℂ × ℂ) : AnalyticAt ℂ F q := ((analyticAt_snd.pow 2).sub analyticAt_fst).pow 2
  have hs (t) (z : ℂ) (he : z ^ 2 = p t) : z ∈ ball (0 : ℂ) 2 := by
    rw [mem_ball, dist_zero_right]
    have h := hb t
    rw [← he, norm_pow] at h
    nlinarith
  have H (t) : IsWeierstrassDisc (fun z ↦ F (p t,z)) 0 2 := by
    refine ⟨by norm_num, fun z _ ↦ (hF _).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,
      fun z hz he ↦ ?_⟩
    exact sphere_disjoint_ball.le_bot ⟨hz, hs t z (sub_eq_zero.mp (sq_eq_zero_iff.mp he))⟩
  have hm (t) (z) : z ∈ (H t).zeros ↔ z ^ 2 = p t := by
    rw [(H t).mem_zeros]
    simp only [F, sq_eq_zero_iff, sub_eq_zero]
    exact and_iff_right_of_imp fun he ↦ ball_subset_closedBall (hs t z he)
  have hc (t) (ht : t ≠ 0) : (H t).zeros.card = 2 := by
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (p t) (n := 2) (by decide)
    have hne : u ≠ 0 := fun he ↦ hn t ht (by rw [← hu, he]; norm_num)
    have he : (H t).zeros = {u, -u} := by
      ext z
      rw [hm, ← hu, sq_eq_sq_iff_eq_or_eq_neg]
      simp
    rw [he, Finset.card_pair (neg_ne_self.mpr hne).symm]
  obtain ⟨g, hg⟩ := IsWeierstrassDisc.exists_path (F := F) H hp (fun _ _ _ ↦ hF _)
    ((hm 0 0).mpr (by rw [h₀]; norm_num))
    (fun z hz ↦ sq_eq_zero_iff.mp (((hm 0 z).mp hz).trans h₀))
    ((hm 1 (-1)).mpr (by rw [h₁]; norm_num))
    (fun t ht ↦ (hc t ht).trans (hc 1 one_ne_zero).symm)
  exact ⟨g, fun t ↦ (hm t _).mp (hg t)⟩

end DiscPaths

section CriticalFibers

open Filter Function TopologicalSpace
open scoped Topology

-- The doubled cusp has a singular, nonreduced equation. Away from the
-- initial point one can keep the first coordinate nonzero.
example (V : Set (ℂ × ℂ)) (hv : V ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 (0 : ℂ × ℂ), (y.2 ^ 2 - y.1 ^ 3) ^ 2 = 0 → y.1 ≠ 0 →
      ∃ γ : Path 0 y, (∀ t, γ t ∈ V ∧ ((γ t).2 ^ 2 - (γ t).1 ^ 3) ^ 2 = 0) ∧
        ∀ t, t ≠ 0 → (γ t).1 ≠ 0 := by
  let G (i : Bool) (q : ℂ × ℂ) := if i then (q.2 ^ 2 - q.1 ^ 3) ^ 2 else q.1
  have ha (i) : AnalyticAt ℂ (G i) 0 := by
    cases i
    · exact analyticAt_fst
    · exact ((analyticAt_snd.pow 2).sub (analyticAt_fst.pow 3)).pow 2
  filter_upwards [hasVanishingPathsAt ha V hv] with y hy he hn
  obtain ⟨γ,hγ,h⟩ := hy
  refine ⟨γ,fun t ↦ ⟨hγ t,?_⟩,fun t ht ↦ mt (h t ht false).mp hn⟩
  by_cases ht : t = 0
  · simp [ht]
  exact (h t ht true).mpr he

example {X B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [CompactSpace B] [TopologicalSpace X] [ChartedSpace C3 X] [IsManifold 𝓘(ℂ,C3) ∞ X]
    {f : X → B} (hf : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ) ∞ f) (hp : IsProperMap f) :
    (f '' {x | ¬ Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ) f x)}).Finite :=
  finite_criticalValues_curve hf hp.isClosedMap

-- No separate description or finiteness assumption on the singular
-- fibers, and no second countability assumption on the threefold.
example {X B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] [Nontrivial B] [TopologicalSpace X] [ChartedSpace C3 X]
    [IsManifold 𝓘(ℂ,C3) ∞ X] [ConnectedSpace X] [T2Space X]
    {f : X → B} (hf : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ) ∞ f) (hp : IsProperMap f)
    (e : C3 ≃ₗ[ℂ] (ℂ × ℂ) × ℂ)
    (h : IsLocallyUpperFamily 𝓘(ℂ, C3)
      (⟨tubeProjection hf.continuous (regularValueOpen e hf hp), continuous_tubeProjection _ _⟩ :
        C(fiberTube hf.continuous (regularValueOpen e hf hp), regularValueOpen e hf hp))) :
    (∀ b, IsPathConnected (f ⁻¹' {b})) ∧ firstBettiNumber B + 1 ≤ firstBettiNumber X :=
  ⟨h.isPathConnected_all_fibers e hf hp, h.firstBettiNumber_add_one_le_of_regular e hf hp⟩

end CriticalFibers

section LocalInoueModels

open Function
open scoped ComplexGeometry.InouePlus

example (d : InoueMatrix) :
    letI := productCharts (ℂ × ℂ) ℂ d.data.Surface ℂ
    HasLocalInoueModels ((ℂ × ℂ) × ℂ)
      (⟨Prod.snd, continuous_snd⟩ : C(d.data.Surface × ℂ, ℂ)) := by
  let := productCharts (ℂ × ℂ) ℂ d.data.Surface ℂ
  have := d.isInoueSurface.surface.connected
  exact (isHolomorphicFiberBundle_product_snd (ℂ × ℂ) ℂ d.data.Surface ℂ).hasLocalInoueModels
    d.isInoueSurface

-- The change of parameter has zero differential at the chosen point.
example (P : InouePlus) :
    let hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z : ℂ ↦ z * z) := contMDiff_id.mul contMDiff_id
    letI := (regularFiberAtlas (LinearEquiv.refl ℂ ((ℂ × ℂ) × ℂ))
      (P.toBase_holomorphic hg) 0 (fun x _ ↦ P.toBase_surjective_mfderiv hg x)).chartedSpace
    IsInoueSurface (ℂ × ℂ) ↥(P.toBase hg ⁻¹' {0}) :=
  P.isInoueSurface_pullbackFiber (contMDiff_id.mul contMDiff_id) 0

example {X B : Type} [TopologicalSpace X] [ChartedSpace C3 X] [IsManifold 𝓘(ℂ,C3) ∞ X]
    [ConnectedSpace X] [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] [LocallyCompactSpace B] {f : X → B}
    (hf : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ) ∞ f) (hp : IsProperMap f) (hX : firstBettiNumber X = 0) :
    ∃ b, (∀ x, f x = b → Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ) f x)) ∧
      ¬ HasInoueModelAt C3 (⟨f,hf.continuous⟩ : C(X,B)) b :=
  exists_regular_not_hasInoueModelAt hf hp.isClosedMap hX

-- In the bundle case it suffices to test a single actual regular fiber.
example {X B F : Type} [TopologicalSpace X] [ChartedSpace C3 X] [IsManifold 𝓘(ℂ,C3) ∞ X]
    [ConnectedSpace X] [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [TopologicalSpace F] [ChartedSpace C2 F] [IsManifold 𝓘(ℂ,C2) ∞ F] {f : X → B}
    (e : C3 ≃ₗ[ℂ] C2 × ℂ) (hf : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ) ∞ f) (hp : IsProperMap f)
    (h : IsHolomorphicFiberBundle C3 ℂ C2 F (tubeProjection hf.continuous (regularValueOpen e hf hp)))
    (hX : firstBettiNumber X = 0) (b : B)
    (hr : ∀ x, f x = b → Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ) f x)) :
    letI := (regularFiberAtlas e hf b hr).chartedSpace
    ¬ IsInoueSurface C2 ↥(f ⁻¹' {b}) :=
  h.not_isInoueSurface_regularFiber e hf hp hX hr

end LocalInoueModels

section Preparation

open Filter Polynomial
open scoped Topology

-- The symmetric functions stay analytic at a collision of two roots.
example {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    ∃ A B : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ B 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), g z = A (z ^ 2) + B (z ^ 2) * z := by
  let F : ℂ × ℂ → ℂ := fun p ↦ p.2 ^ 2 - p.1
  have hF : AnalyticAt ℂ F (0,0) := (analyticAt_snd.pow 2).sub analyticAt_fst
  have ho : analyticOrderAt (fun z ↦ F (0,z)) 0 = ((2 : ℕ) : ℕ∞) := by
    refine (show AnalyticAt ℂ (fun z ↦ F (0,z)) 0 from
      hF.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).analyticOrderAt_eq_natCast.mpr
        ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, ?_⟩
    simp [F]
  obtain ⟨Q,R,_,hr,he⟩ := weierstrass_division hF (ho.trans_ne (ENat.natCast_ne_top _))
    (G := fun p ↦ g p.2) (hg.comp_of_eq analyticAt_snd rfl)
  rw [analyticOrderNatAt, ho, ENat.toNat_natCast] at hr
  refine ⟨_, _, hr.coeff 0, hr.coeff 1, ?_⟩
  have ht : Tendsto (fun z : ℂ ↦ (z ^ 2,z)) (𝓝 0) (𝓝 (0,0)) := by
    simpa using (continuousAt_id.pow 2).prodMk_nhds
      (continuousAt_id (x := (0 : ℂ)))
  filter_upwards [ht.eventually he, (ht.fst_nhds).eventually hr.degree_lt] with z hz hd
  have hl : (R (z ^ 2)).natDegree < 2 := by
    by_cases h : R (z ^ 2) = 0
    · simp [h]
    exact (natDegree_lt_iff_degree_lt h).mpr hd
  simpa [F, eval_eq_sum_range' hl, Finset.sum_range_succ] using hz

-- Division by a unit forces the entire polynomial family to vanish as a germ.
example {R : ℂ → ℂ[X]} (h : IsWeierstrassRemainderAt R 0 0) : R =ᶠ[𝓝 0] 0 := by
  filter_upwards [h.degree_lt] with x hx
  change R x = 0
  ext n
  rw [coeff_zero]
  exact ((R x).degree_lt_iff_coeff_zero 0).mp hx n (Nat.zero_le n)

end Preparation

section AnalyticLoci

-- The union of the two coordinate axes is locally path connected at the crossing.
example : LocallyPathConnectedSpace
    ({z : ℂ × ℂ | z.1 = 0} ∪ {z : ℂ × ℂ | z.2 = 0} : Set (ℂ × ℂ)) := by
  have h := isAnalyticSubset_fiber
    (ContinuousLinearMap.fst ℂ ℂ ℂ).contMDiff (0 : ℂ)
  have k := isAnalyticSubset_fiber (ContinuousLinearMap.snd ℂ ℂ ℂ).contMDiff (0 : ℂ)
  exact (h.union k).locallyPathConnectedSpace

-- Intersect a fiber with the locus of rank at most one.
example {f : C3 → C2} (hf : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ,C2) ∞ f) (y : C2) :
    IsAnalyticSubset C3 ((f ⁻¹' {y}) ∩
      {x | finrank ℂ (modelDifferential C3 C2 f x).range < 2}) :=
  (isAnalyticSubset_fiber hf y).inter (isAnalyticSubset_rank_lt hf 2)

-- A period on the complement of any analytic subset has at most one
-- extension. The disc test and local potentials give existence.
example (U : TopologicalSpace.Opens C3) (h : IsAnalyticSubset C3 ((U : Set C3)ᶜ : Set C3))
    (hn : (U : Set C3).Nonempty) (L : FirstHomology U →+ ℝ)
    (hp : HasPeriodPotential L) (hd : ZeroOnPuncturedDiscs 𝓘(ℂ,C3) L) :
    ∃! N : FirstHomology C3 →+ ℝ,
      N.comp (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(U,C3))) = L :=
  h.existsUnique_extension hn hp hd

end AnalyticLoci

section Sard

-- Unequal dimensions do not prevent a density statement.
example {f : C3 → C2} (hf : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ,C2) ∞ f) :
    Dense {y | ∀ x, f x = y → Function.Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ,C2) f x)} :=
  dense_regularValues_of_lindelof hf

-- A complex curve cannot fill the plane by a proper holomorphic map.
example {f : ℂ → C2} (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ,C2) ∞ f) (hp : IsProperMap f) :
    ¬ Function.Surjective f := by
  intro hs
  have := finrank_le_of_surjective_proper hf hp hs
  simp [C2] at this

end Sard

section ProperImages

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace C3 X] [IsManifold 𝓘(ℂ,C3) ∞ X]
  [T2Space X] [TopologicalSpace Y] [ChartedSpace C2 Y] [IsManifold 𝓘(ℂ,C2) ∞ Y]
  [T2Space Y] {f : X → Y} (hf : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ,C2) ∞ f)
  (hp : IsProperMap f) {ι : Type*} (L : LineCocycle C3 X ι)

-- Critical values form an analytic set, even for a higher dimensional base.
include hf hp in
example : IsAnalyticSubset C2 (f '' {x | ¬ Function.Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ,C2) f x)}) :=
  (isAnalyticSubset_criticalPoints hf).image hf hp

-- Both ordinary and higher pushforwards are taken on the given structure sheaf.
include hp in
example (m : ℤ) :
    ((holomorphicPushforward hf).obj (canonicalPowerModule C3 X m)).IsFiniteType :=
  isFiniteType_directImage_canonicalPower hf hp m

include hp in
example (q : ℕ) : IsCoherent (higherDirectImage hf L.moduleSheaf q) :=
  L.isCoherent.higherDirectImage hf hp q

-- This is the existing complex module structure, including in positive degree.
example [CompactSpace X] (q : ℕ) : FiniteDimensional ℂ (L.cohomology q) :=
  L.finiteDimensional_cohomology q

example [CompactSpace X] (m : ℤ) (q : ℕ) :
    FiniteDimensional ℂ (moduleCohomology (canonicalPowerModule C3 X m) q) :=
  finiteDimensional_canonicalPowerCohomology C3 X m q

end ProperImages

section Meridians

open TopologicalSpace

variable {X : Type*} [TopologicalSpace X] [ChartedSpace C3 X] [IsManifold 𝓘(ℂ,C3) ∞ X]
  [PreconnectedSpace X] {U : Opens X} (h : IsAnalyticSubset C3 ((U : Set X)ᶜ : Set X))
  (hn : (U : Set X).Nonempty)

include h hn

-- Allow torsion in the coefficients and do not choose a potential.
example (n : ℕ) (L : FirstHomology U →+ ZMod n) :
    (∃! M : FirstHomology X →+ ZMod n,
      M.comp (FirstHomology.map (⟨Subtype.val,continuous_subtypeVal⟩ : C(U,X))) = L) ↔
      chartMeridians C3 U ⊆ (L.ker : Set (FirstHomology U)) :=
  h.existsUnique_period_iff_meridians hn

example :
    (FirstHomology.map (⟨Subtype.val,continuous_subtypeVal⟩ : C(U,X))).ker =
      AddSubgroup.closure (chartMeridians C3 U) :=
  h.ker_firstHomology_map_eq_closure_chartMeridians hn

example (a : FirstHomology U) :
    h.isAnalyticComplement.meridianQuotient hn (QuotientAddGroup.mk a) =
      (FirstHomology.map (⟨Subtype.val,continuous_subtypeVal⟩ : C(U,X))) a :=
  h.isAnalyticComplement.meridianQuotient_mk hn a

end Meridians

section ConnectedFibers

variable {X B : Type} [TopologicalSpace X] [ChartedSpace C3 X] [IsManifold 𝓘(ℂ,C3) ∞ X]
  [T2Space X] [PreconnectedSpace X] [TopologicalSpace B] [ChartedSpace C2 B]
  [IsManifold 𝓘(ℂ,C2) ∞ B] [T2Space B] [PreconnectedSpace B] {f : X → B}
  (hf : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ,C2) ∞ f) (hp : IsProperMap f) {b : B}
  (hb : ∀ x, f x = b → Function.Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ,C2) f x))
  (hc : IsConnected (f ⁻¹' {b}))

include hf hp hb hc

-- One connected regular fiber also controls fibers over critical values.
example (c : B) : IsPathConnected (f ⁻¹' {c}) :=
  isPathConnected_fiber_of_one_regularFiber hf hp hb hc c

example (x : X) :
    Function.Surjective (FundamentalGroup.map (⟨f,hf.continuous⟩ : C(X,B)) x) :=
  surjective_fundamentalGroup_map_of_one_regularFiber hf hp hb hc x

example : firstBettiNumber B ≤ firstBettiNumber X :=
  firstBettiNumber_le_of_one_regularFiber hf hp hb hc

example (L : FirstHomology (fiberTube hf.continuous (regularValueLocus hf hp)) →+ ℤ) :
    (∃! M : FirstHomology X →+ ℤ, M.comp (FirstHomology.map (⟨Subtype.val,
      continuous_subtypeVal⟩ : C(fiberTube hf.continuous (regularValueLocus hf hp), X))) = L) ↔
      chartMeridians C3 (fiberTube hf.continuous (regularValueLocus hf hp)) ⊆ L.ker := by
  let : Nonempty B := ⟨b⟩
  exact existsUnique_period_iff_regularTube_meridians hf hp
    (surjective_of_nonempty_regularFiber hf hp hb hc.nonempty)

end ConnectedFibers

section MarkedInoue

open RealUpperAffine

-- The abstract group may be fixed before choosing the presentation of a fiber.
example (G : Type*) [Group G] :
    ∃ S : Set (G →* RealUpperAffine), S.Finite ∧ S.ncard ≤ 4 ∧
      ∀ ρ, IsInoueAction ρ → ∃ σ ∈ S, PositivelyConjugate σ ρ := by
  obtain ⟨S,hS,hn,_,he⟩ := exists_four_inoue_actions G
  exact ⟨S,hS,hn,he⟩

variable {T X G : Type*} [TopologicalSpace X] [ChartedSpace C2 X] [TopologicalSpace T]
  [ChartedSpace C2 T] [SimplyConnectedSpace T] [Group G] [MulAction G T]
  {p : T → X} (h : IsInoueSurface C2 X) (hp : IsQuotientCoveringMap p G)
  (hd : IsLocalDiffeomorph 𝓘(ℂ,C2) 𝓘(ℂ,C2) ∞ p)

include h hp hd

example : ∃ (ρ : G →* RealUpperAffine) (f : T → ℂ),
    IsInoueAction ρ ∧ IsUpperSection C2 ρ f ∧ IsOpenMap f := by
  obtain ⟨ρ,f,hρ,hf,ho,_⟩ := (h.universalCover hp hd).exists_common_coordinate
  exact ⟨ρ,f,hρ,hf,ho⟩

-- The linear problem has trivial kernel even for a different choice of slope.
example {ρ : G →* RealUpperAffine} (hr : HasExpansion ρ) {f : T → ℂ}
    (hf : ContMDiff 𝓘(ℂ,C2) 𝓘(ℂ) ∞ f) (he : ∀ a : G, ∀ x, f (a • x) = (ρ a).a * f x) :
    f = 0 :=
  funext ((h.universalCover hp hd).eq_zero_of_slope hr hf he)

end MarkedInoue

section InoueCoordinates

open TopologicalSpace RealUpperAffine

variable {T X B G : Type*} [TopologicalSpace X] [ChartedSpace C3 X] [IsManifold 𝓘(ℂ,C3) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [TopologicalSpace T] [Group G] [MulAction G T]
  {p : T → X} {π : X → B} {A : ∀ b, EmbeddedAtlas C2 C3 (π ⁻¹' {b})}
  (H : IsInoueFiberCover p A) (e : C3 ≃ₗ[ℂ] C2 × ℂ)
  (hp : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ) ∞ π) (hpr : IsProperMap π)
  (hd : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ) π x))

include H e hp hpr hd

-- A single expanding action works for all fibers over a neighborhood.
example (D : CoverBranches p G) (b : B) :
    ∃ (V : Opens B) (ρ : G →* RealUpperAffine) (w : T → ℂ), b ∈ V ∧ HasExpansion ρ ∧
      (∀ c ∈ V, letI := (A c).chartedSpace; D.UpperOn C2 (π ⁻¹' {c}) ρ w) ∧
      ∀ i, ContMDiffOn 𝓘(ℂ,C3) 𝓘(ℂ) ∞ (w ∘ D.lift i) (D.domain i ∩ π ⁻¹' V) := by
  obtain ⟨V,ρ,w,hb,hr,hw,ha⟩ := D.exists_inoue_coordinate H e hp hpr hd b
  exact ⟨V,ρ,w,hb,hr.hasExpansion,hw,fun i x hx ↦ (ha i x hx.1 hx.2).contMDiffWithinAt⟩

end InoueCoordinates

section InoueRegular

open TopologicalSpace

variable {X B : Type} [TopologicalSpace X] [ChartedSpace C3 X] [IsManifold 𝓘(ℂ,C3) ∞ X]
  [T2Space X] [ConnectedSpace X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [ConnectedSpace B] {π : X → B}
  (e : C3 ≃ₗ[ℂ] C2 × ℂ) (hp : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ) ∞ π)

-- No assumption on the map over the closed discrete exceptional set.
example {V : Opens B} (hd : IsDiscrete (V : Set B)ᶜ) (hn : (V : Set B).Nonempty)
    (h : HasInoueFibersOn e hp V) : firstBettiNumber B + 1 ≤ firstBettiNumber X :=
  h.firstBettiNumber_add_one_le hd hn

variable (hpr : IsProperMap π)
  (h : ∀ b (hb : ∀ x, π x = b → Function.Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ) π x)),
    letI := (regularFiberAtlas e hp b hb).chartedSpace; IsInoueSurface C2 (π ⁻¹' {b}))

include hpr h

example : firstBettiNumber B + 1 ≤ firstBettiNumber X :=
  firstBettiNumber_add_one_le_of_inoue_regularFibers e hp hpr.isClosedMap h

-- Evaluate the same character on the original level sets of any two regular values.
example (c d : B)
    (hc : ∀ x, π x = c → Function.Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ) π x))
    (hd : ∀ x, π x = d → Function.Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ) π x)) :
    ∃ (L : FirstHomology X →+ ℝ) (a : FirstHomology (π ⁻¹' {c})) (b : FirstHomology (π ⁻¹' {d})),
      0 < L (FirstHomology.map (⟨Subtype.val,continuous_subtypeVal⟩ : C(π ⁻¹' {c},X)) a) ∧
      0 < L (FirstHomology.map (⟨Subtype.val,continuous_subtypeVal⟩ : C(π ⁻¹' {d},X)) b) := by
  obtain ⟨L,_,_,he⟩ := exists_positive_period_of_inoue_regularFibers e hp hpr.isClosedMap h
  obtain ⟨a,ha⟩ := he c hc
  obtain ⟨b,hb⟩ := he d hd
  exact ⟨L,a,b,ha,hb⟩

omit h in
example (hz : firstBettiNumber X = 0) :
    ∃ c, ∃ hc : ∀ x, π x = c → Function.Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ) π x),
      letI := (regularFiberAtlas e hp c hc).chartedSpace
      ¬ IsInoueSurface C2 (π ⁻¹' {c}) :=
  exists_regular_not_isInoueSurface e hp hpr.isClosedMap hz

end InoueRegular

section RealPeriods

-- Use the underlying real atlases on two compact surfaces.
example : letI := isManifold_real C2 HopfSurface
    Cardinal.toENat (Module.rank ℝ (FirstDeRham C2 HopfSurface)) = 1 := by
  let := ChartedSpace.locallyPathConnectedSpace C2 HopfSurface
  let : PathConnectedSpace HopfSurface := PathConnectedSpace.of_locallyPathConnectedSpace
  let := isManifold_real C2 HopfSurface
  rw [← firstBettiNumber_eq_rank_firstDeRham]
  exact (hasPuncturedCover_hopfManifold (E := C2) (Units.mk0 (2 : ℂ) two_ne_zero)).firstBettiNumber_eq
    (by simp [C2])

example : letI := isManifold_real C2 Torus
    Cardinal.toENat (Module.rank ℝ (FirstDeRham C2 Torus)) = 4 := by
  let := compactSpace_complexTorus periods
  let := isManifold_real C2 Torus
  rw [← firstBettiNumber_eq_rank_firstDeRham]
  exact (isComplexTorus_translationQuotient periods).firstBettiNumber_surface (by simp [C2])

example (α : RealOneForm C2 {x : C2 // x ≠ 0}) (h : α.Closed) : α.Exact := by
  let := simplyConnectedSpace_punctured (E := C2) (by simp [C2])
  let := isManifold_real C2 {x : C2 // x ≠ 0}
  exact h.exact_of_firstBettiNumber_eq_zero (firstBettiNumber_eq_zero_of_simplyConnected _)

open TopologicalSpace

example {U : Opens C2} (ha : IsAnalyticSubset C2 ((U : Set C2)ᶜ : Set C2))
    (hn : (U : Set C2).Nonempty) {L : FirstHomology U →+ ℝ} {α : RealOneForm C2 U}
    (h : α.IsPeriod L) (hm : chartMeridians C2 U ⊆ (L.ker : Set (FirstHomology U))) :
    α.Exact := by
  obtain ⟨β,hb,he⟩ :=
    (ha.isAnalyticComplement.exists_closed_form_iff_meridians hn h).mpr hm
  let := isManifold_real C2 C2
  let := ha.isAnalyticComplement.pathConnected hn
  have hz := hb.exact_of_firstBettiNumber_eq_zero (firstBettiNumber_eq_zero_of_simplyConnected _)
  have hi : ContMDiff 𝓘(ℝ,C2) 𝓘(ℝ,C2) ∞ (Subtype.val : U → C2) := contMDiff_subtypeVal
  have e := (((hz.pullback hi).isPeriod_zero).exact_sub_iff h).mp he
  exact RealOneForm.exact_iff_isPeriod_zero.mpr (e.symm ▸ h)

-- A single global smooth form works on the actual regular level sets.
example {X B : Type} [TopologicalSpace X] [ChartedSpace C3 X] [IsManifold 𝓘(ℂ,C3) ∞ X]
    [T2Space X] [ConnectedSpace X] [CompactSpace X] [TopologicalSpace B] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] {π : X → B}
    (e : C3 ≃ₗ[ℂ] C2 × ℂ) (hp : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ) ∞ π)
    (h : ∀ b (hb : ∀ x, π x = b → Function.Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ) π x)),
      letI := (regularFiberAtlas e hp b hb).chartedSpace; IsInoueSurface C2 (π ⁻¹' {b})) :
    ∃ β : RealOneForm C3 X, β.Closed ∧
      ∀ b (hb : ∀ x, π x = b → Function.Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ) π x)),
        letI := (regularFiberAtlas e hp b hb).chartedSpace
        ∀ x : ↥(π ⁻¹' {b}), ∃ f : ℝ → ↥(π ⁻¹' {b}), ContMDiff 𝓘(ℝ) 𝓘(ℝ,C2) ∞ f ∧
          f 0 = x ∧ f 1 = x ∧ 0 < ∫ t in (0 : ℝ)..1, β.coeff (Subtype.val ∘ f) t 1 := by
  obtain ⟨β,hβ,hf⟩ := exists_fiber_generator_of_inoue_regularFibers e hp hp.continuous.isClosedMap h
  refine ⟨β,hβ,fun b hb ↦ ?_⟩
  let A := regularFiberAtlas e hp b hb
  let := A.chartedSpace
  let := A.isManifold
  let := isManifold_real C2 (π ⁻¹' {b})
  let := (h b hb).surface.connected
  intro x
  obtain ⟨ha,hn,_⟩ := hf b hb
  obtain ⟨f,hg,hx,hy,hp'⟩ := ha.exists_positive_integral hn x
  refine ⟨f,hg,hx _ le_rfl,hy _ le_rfl,?_⟩
  rw [RealOneForm.coeff_comp β (contMDiff_real A.contMDiff_val) hg]
  exact hp'

end RealPeriods

namespace ChernClasses

open RiemannSphere LineCocycle
open scoped ComplexGeometry.RiemannSphere

-- The integral class distinguishes all twists, including negative ones.
example (m n : ℤ) :
    (hyperplane.power m).firstChern = (hyperplane.power n).firstChern ↔ m = n := by
  rw [firstChern_power,firstChern_power]
  exact hyperplane_firstChern_injective.eq_iff

example : (canonicalLine ℂ RiemannSphere).rationalFirstChern ≠ 0 :=
  canonical_rationalFirstChern_ne_zero

example : ¬ Subsingleton (ANNS.AlgebraicTopology.SingularCohomology RiemannSphere ℚ 2) :=
  fun h ↦ secondBettiNumber_pos.ne' ((bettiNumber_eq_zero_iff_rationalCohomology 2).mpr h)

variable {X B : Type} [TopologicalSpace X] [ChartedSpace C3 X] [IsManifold 𝓘(ℂ,C3) ∞ X]
  [T2Space X] [CompactSpace X] [TopologicalSpace B] [ChartedSpace ℂ B] [T2Space B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : X → B}

-- A rational curve in the total space cannot see a twist of exponent -1.
example {ι : Type*} (L : LineCocycle C3 X ι) {i : RiemannSphere → X}
    (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,C3) ∞ i) (h : bettiNumber X 2 = 0) :
    (L.pullback hi).picardClass ≠ hyperplane.picardClass ^ (-1 : ℤ) :=
  fun he ↦ (by norm_num : (-1 : ℤ) ≠ 0) (L.exponent_eq_zero_of_pullback_sphere hi h he)

-- No assumptions on singular fibers, connectedness or a local product.
example (e : C3 ≃ₗ[ℂ] C2 × ℂ) (hp : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ) ∞ p)
    (h : bettiNumber X 2 = 0) (b : B)
    (hy : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ) p x)) :
    let A := regularFiberAtlas e hp b hy
    letI := A.chartedSpace
    letI := A.isManifold
    letI := paracompactSpace_fiber hp.continuous b
    (canonicalLine C2 ↥(p ⁻¹' {b})).rationalFirstChern = 0 :=
  regularFiber_rationalFirstChern_of_bettiNumber_eq_zero e hp b hy h

end ChernClasses

namespace Minimality

open RiemannSphere
open scoped ComplexGeometry.RiemannSphere

variable {S : Type} [TopologicalSpace S] [ChartedSpace C2 S] [IsManifold 𝓘(ℂ,C2) ∞ S]
  [T2Space S] [CompactSpace S] {i : RiemannSphere → S}

-- The quotient of ambient tangent spaces is constructed for every embedding.
example (C : IsEmbeddedRationalCurve C2 i) :
    Nonempty (NormalProjection C2 i (normalLine C.holomorphic)) :=
  ⟨normalLineProjection (LinearEquiv.ofFinrankEq (R := ℂ) C2 (ℂ × ℂ)
    (by simp [C2,finrank_prod])) C.holomorphic C.immersion⟩

example (C : IsExceptionalCurveOfFirstKind C2 i) :
    ((canonicalLine C2 S).pullback C.holomorphic).picardClass =
      hyperplane.picardClass ^ (-1 : ℤ) := C.canonical_restriction (by simp [C2])

example (h : 0 < canonicalOrder C2 S) : IsMinimalSurface C2 S :=
  isMinimalSurface_of_canonicalOrder_pos (by simp [C2]) h

-- On the actual level, the ambient Betti condition is enough.
example {X B : Type} [TopologicalSpace X] [ChartedSpace C3 X] [IsManifold 𝓘(ℂ,C3) ∞ X]
    [T2Space X] [CompactSpace X] [TopologicalSpace B] [ChartedSpace ℂ B]
    [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : X → B}
    (e : C3 ≃ₗ[ℂ] C2 × ℂ) (hp : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ) ∞ p)
    (h : bettiNumber X 2 = 0) (b : B)
    (hy : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ) p x)) :
    let A := regularFiberAtlas e hp b hy
    letI := A.chartedSpace
    letI := A.isManifold
    letI := paracompactSpace_fiber hp.continuous b
    IsMinimalSurface C2 ↥(p ⁻¹' {b}) ∧
      (canonicalLine C2 ↥(p ⁻¹' {b})).rationalFirstChern = 0 :=
  ⟨regularFiber_isMinimal_of_bettiNumber_eq_zero e hp b hy (by simp [C2]) h,
    regularFiber_rationalFirstChern_of_bettiNumber_eq_zero e hp b hy h⟩

end Minimality

namespace SmoothIntersection

open RiemannSphere
open scoped ComplexGeometry.RiemannSphere

-- The intersection multiplicity of w = 0 and w = z^n at zero is n.
-- For n = 0 the graph misses the divisor.
private def axis : Set (ℂ × ℂ) := {p | p.2 = 0}

private theorem axis_equation (x : ℂ × ℂ) :
    IsRegularEquationAt (ℂ × ℂ) axis Prod.snd x := by
  let p := ContinuousLinearMap.snd ℂ ℂ ℂ
  refine ⟨p.contDiff.contMDiff.contMDiffAt,Filter.Eventually.of_forall (fun _ ↦ Iff.rfl),?_⟩
  intro _
  change Function.Surjective (mfderiv 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) p x)
  rw [mfderiv_eq_fderiv,p.fderiv]
  exact fun z ↦ ⟨(0,z),rfl⟩

private theorem axis_smooth : IsSmoothHypersurface ℂ (ℂ × ℂ) axis :=
  (isSmoothHypersurface_iff_local_equations (LinearEquiv.refl ℂ (ℂ × ℂ))).mpr
    fun x ↦ ⟨_,axis_equation x⟩

example (n : ℕ) :
    let hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ (fun z : ℂ ↦ (z,z^n)) :=
      (contDiff_id.prodMk (contDiff_id.pow n)).contMDiff
    axis_smooth.intersectionOrder hi 0 = n := by
  intro hi
  rw [axis_smooth.intersectionOrder_eq hi (axis_equation _)]
  change curveOrderAt (fun z : ℂ ↦ id z ^ n) 0 = _
  rw [curveOrderAt_pow contMDiffAt_id,curveOrderAt_model,analyticOrderAt_id]
  simp

variable {S : Type} [TopologicalSpace S] [ChartedSpace C2 S] [IsManifold 𝓘(ℂ,C2) ∞ S]
  [T2Space S] [CompactSpace S] {i : RiemannSphere → S}

example (C : IsEmbeddedRationalCurve C2 i) :
    IsExceptionalCurveOfFirstKind C2 i ↔
      C.selfIntersection (by simp [C2]) < 0 ∧
      (canonicalLine C2 S).degreeOnCurve C.holomorphic < 0 :=
  C.exceptional_iff_negative (by simp [C2])

example (C : IsEmbeddedRationalCurve C2 i) :
    (0 < bettiNumber S 2) ∧ ((canonicalLine C2 S).rationalFirstChern = 0 →
      C.selfIntersection (by simp [C2]) = -2) :=
  ⟨C.secondBettiNumber_pos (by simp [C2]), C.selfIntersection_eq_neg_two (by simp [C2])⟩

-- The ambient threefold need not carry a fibration.
example {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    [ChartedSpace C3 X] [IsManifold 𝓘(ℂ,C3) ∞ X] (e : C3 ≃ₗ[ℂ] C2 × ℂ)
    {j : S → X} (hj : ContMDiff 𝓘(ℂ,C2) 𝓘(ℂ,C3) ∞ j) (he : Topology.IsEmbedding j)
    (hij : ∀ x, Function.Injective (mfderiv 𝓘(ℂ,C2) 𝓘(ℂ,C3) j x))
    (h : bettiNumber X 2 = 0) : IsMinimalSurface C2 S :=
  hypersurface_isMinimal_of_bettiNumber_eq_zero e hj
    (hj.continuous.isClosedEmbedding he.injective) hij (by simp [C2]) h

end SmoothIntersection

namespace EulerAndDegree

open RiemannSphere
open scoped ComplexGeometry.RiemannSphere

-- Both signs occur on the same curve.
example (m : ℤ) : (hyperplane.power m).eulerNumber = m := by
  rw [LineCocycle.eulerNumber_eq_degree, LineCocycle.degree_power, degree_hyperplane, mul_one]

example : (canonicalLine ℂ RiemannSphere).eulerNumber = -2 := by
  rw [LineCocycle.eulerNumber_eq_degree, degree_canonicalLine]

example : hyperplane.eulerClass ≠ 0 := by
  rw [Ne, LineCocycle.eulerClass_eq_zero_iff_degree_eq_zero, degree_hyperplane]
  exact one_ne_zero

-- No local product over the whole base is needed at a specified regular value.
example {X B : Type} [TopologicalSpace X] [ChartedSpace C3 X] [IsManifold 𝓘(ℂ,C3) ∞ X]
    [T2Space X] [CompactSpace X] [TopologicalSpace B] [ChartedSpace ℂ B]
    [T1Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : X → B}
    (e : C3 ≃ₗ[ℂ] C2 × ℂ) (hp : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ) ∞ p)
    (h : bettiNumber X 2 = 0) (b : B)
    (hy : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ) p x)) :
    let A := regularFiberAtlas e hp b hy
    letI := A.chartedSpace
    letI := A.isManifold
    letI := regularFiber_finiteCWType hp b hy e
    IsMinimalSurface C2 ↥(p ⁻¹' {b}) ∧ eulerChar ↥(p ⁻¹' {b}) = 0 := by
  have hD : finrank ℂ C3 = 3 := by simp [C3, finrank_prod]
  have hF : finrank ℂ C2 = 2 := by simp [C2]
  let A := regularSurfaceFiberAtlas (F := C2) hD hF hp b hy
  let := A.chartedSpace
  let := A.isManifold
  let := paracompactSpace_fiber hp.continuous b
  let := regularFiber_finiteCWType hp b hy e
  have hs := regularFiber_surface_invariants hD hF hp b hy h
  exact ⟨hs.minimal, (topologicalEulerChar_eq_eulerChar ↥(p ⁻¹' {b})).symm ▸ hs.topologicalEuler⟩

end EulerAndDegree

namespace CurveComparison

open LineCocycle RiemannSphere
open scoped ComplexGeometry.RiemannSphere ENat

-- Test the preferred two charts against the genus comparison and the degree of the hyperplane.
example : firstBettiNumber RiemannSphere = 0 :=
  (firstBettiNumber_eq_zero_iff_sphere RiemannSphere).mpr ⟨Diffeomorph.refl _ _ ∞⟩

example (D : Function.locallyFinsupp RiemannSphere ℤ) (hD : 0 ≤ D)
    (hd : CurveDivisor.degree D = 3) :
    Function.Surjective ((hyperplane.power 2).jetEvaluation D) := by
  have hg := (curveGenus_eq_zero_iff_sphere RiemannSphere).mpr ⟨Diffeomorph.refl _ _ ∞⟩
  apply surjective_jetEvaluation_of_degree _ D hD
  rw [hg, degree_power, degree_hyperplane, hd]
  norm_num

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] [ConnectedSpace B]

-- A pullback can have degree zero, including when the map is constant.
example {f : B → RiemannSphere} (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ f) :
    (hyperplane.pullback hf).degree = (TauCeti.RiemannSurface.degree f : ℤ) := by
  rw [degree_pullback, degree_hyperplane, mul_one]

-- Positive twists kill the first cohomology of the canonical bundle.
example (b : B) :
    Subsingleton (((canonicalLine ℂ B).tensor (CurveDivisor.line (CurveDivisor.point b))).cohomology 1) :=
  kodairaVanishing_curve _ (by rw [degree_divisor, CurveDivisor.degree_point]; decide)

-- Compute the pairing after two homomorphisms as one trace.
example {ι κ : Type*} {L : LineCocycle ℂ B ι} {N : LineCocycle ℂ B κ}
    (f : L.Hom N) (g : N.Hom (canonicalLine ℂ B)) (x : L.cohomology 1) :
    N.serreDuality g (moduleCohomologyMap 1 f.moduleMap x) =
      serreTrace B (moduleCohomologyMap 1 (g.comp f).moduleMap x) := by
  rw [serreDuality_naturality, serreDuality_apply]

end CurveComparison

namespace SingularComparison

open CategoryTheory Singular ANNS.AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

-- Mod-two pullback is injective as soon as integral first homology maps onto the target.
example {f : C(X, Y)} (hs : Function.Surjective (FirstHomology.map f)) :
    Function.Injective (singularPullback (ZMod 2) f 1) :=
  injective_singularPullback_one _ hs

-- In rational cohomology the same assertion holds for rational chains.
example {f : C(X, Y)} (hs : Function.Surjective (FirstHomology.map f)) :
    Function.Injective (fun x : RationalCohomology Y 1 ↦
      TopCat.singularCohomologyMap (TopCat.ofHom f) 1 x) := by
  intro α β h
  apply (rationalCohomologyEquiv Y 1).injective
  apply injective_singularPullback_one ℚ hs
  rw [← rationalCohomologyEquiv_pullback, ← rationalCohomologyEquiv_pullback]
  exact congrArg (rationalCohomologyEquiv X 1) h

-- The vanishing assertion only needs the rank in degree two.
example [Subsingleton (FirstHomology X)] (hb : bettiNumber X 2 = 0) :
    Subsingleton (IntegralCohomology X 2) :=
  subsingleton_integralCohomology_of_bettiNumber_eq_zero X 1 hb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [T2Space X] [CompactSpace X] {ι : Type*} (L : LineCocycle E X ι)

-- Compare the two evaluations, including the lift in the Thom coefficients.
example (z : IntegralHomology X 2) :
    ((TopCat.of X).singularKronecker ℚ 2
      (IntegralCohomology.toRational X 2 L.firstChernLift)).hom
        (IntegralHomology.toRational X 2 z) =
      evalSingular X ℚ 2 L.rationalFirstChern z := by
  rw [singularKronecker_toRational, LineCocycle.kronecker_firstChernLift,
    LineCocycle.rationalFirstChern, eval_rationalize]

-- A single positive exponent works for all line bundles, without simple connectivity.
example [IsManifold 𝓘(ℂ, E) ∞ X] (hb : bettiNumber X 2 = 0) :
    ∃ n : ℕ, n > 0 ∧ ∀ K : LineCocycle E X ι, (K.power n).IsContinuouslyTrivial := by
  obtain ⟨n, hn, h⟩ := LineCocycle.exists_uniform_continuouslyTrivial_power E X hb
  exact ⟨n, hn, fun K ↦ h K⟩

end SingularComparison

namespace PointChern

open CategoryTheory Singular ANNS.AlgebraicTopology

-- The exponential path exists and its winding functional detects every multiple.
example : ∃ p : Path (1 : Circle) 1, (∀ t, p t = Circle.exp (2 * Real.pi * t)) ∧
    ∀ n : ℤ, Winding.circlePeriods (n • (hurewicz 1 (.of (.mk p))).toAdd) = n := by
  let p : Path (1 : Circle) 1 :=
    { toFun := fun t ↦ Circle.exp (2 * Real.pi * t)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  refine ⟨p, fun _ ↦ rfl, fun n ↦ ?_⟩
  erw [map_zsmul Winding.circlePeriods, Winding.circlePeriods_expLoop p (fun _ ↦ rfl),
    zsmul_eq_mul, mul_one, Int.cast_id]

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]

-- A local boundary with the reverse orientation evaluates to minus one.
open CurveDivisor in
example [ParacompactSpace B] (b : B) {D : Set B} (hD : IsOpen D) (hb : b ∈ D)
    (hs : D ⊆ (chartAt ℂ b).source) (u : IntegralHomology B 2)
    (t : ((subsetPair (puncturedPatch b D)).chainComplex integerCoefficients.{0}).homology 2)
    (h : (subsetPair ({b}ᶜ : Set B)).homologyπ integerCoefficients.{0} 2 u =
      SSetPair.homologyMap (subsetPairMap D {b}ᶜ) integerCoefficients.{0} 2 t)
    (p : Path (1 : Circle) 1) (hp : ∀ s, p s = Circle.exp (2 * Real.pi * s))
    (ht : FirstHomology.map (Winding.radial (puncturedParameter b D hs)
        (puncturedParameter_ne_zero b D hs))
        ((subsetPair (puncturedPatch b D)).homologyδ integerCoefficients.{0} 2 1 rfl t) =
          -(hurewicz 1 (.of (.mk p))).toAdd) :
    (line (point b)).chernPeriods u = -1 := by
  erw [chernPeriods_point_eq_circle b hD hb hs u t h, ht, map_neg,
    Winding.circlePeriods_expLoop p hp]

-- Normalizing the point periods suffices for arbitrary atlas universes.
example [CompactSpace B] [ConnectedSpace B] (u : IntegralHomology B 2)
    (h : ∀ b : B, (CurveDivisor.line (CurveDivisor.point b)).chernPeriods u = 1)
    {ι : Type*} (L : LineCocycle ℂ B ι) : L.chernPeriods u = L.degree := by
  have hu := (LineCocycle.chernPeriods_eq_mul_degree_iff u 1).mpr h L.centered
  unfold LineCocycle.chernPeriods at hu ⊢
  rwa [L.centeredIso.firstChern_eq, L.centeredIso.degree_eq, one_mul] at hu

end PointChern

namespace DegreeAndBetti

open RiemannSphere
open scoped ComplexGeometry.RiemannSphere

example (m : ℤ) :
    (hyperplane.power m).chernPeriods (complexFundamentalClass RiemannSphere) = -m := by
  rw [LineCocycle.chernPeriods_complexFundamentalClass, LineCocycle.degree_power,
    degree_hyperplane, mul_one]

example (m : ℤ) :
    (hyperplane.power m).chernPeriods (-complexFundamentalClass RiemannSphere) = m := by
  rw [LineCocycle.chernPeriods_neg_complexFundamentalClass, LineCocycle.degree_power,
    degree_hyperplane, mul_one]

example (m : ℤ) : (hyperplane.power m).IsContinuouslyTrivial ↔ m = 0 := by
  rw [LineCocycle.isContinuouslyTrivial_iff_degree_eq_zero, LineCocycle.degree_power,
    degree_hyperplane, mul_one]

example {X B : Type} [TopologicalSpace X] [ChartedSpace C3 X] [IsManifold 𝓘(ℂ,C3) ∞ X]
    [T2Space X] [CompactSpace X] [TopologicalSpace B] [ChartedSpace ℂ B]
    [T1Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : X → B}
    (hp : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ) ∞ p)
    (h : bettiNumber X 2 = 0) (b : B)
    (hy : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ) p x))
    (hc : ConnectedSpace ↥(p ⁻¹' {b})) (h₁ : firstBettiNumber ↥(p ⁻¹' {b}) = 1) :
    bettiNumber ↥(p ⁻¹' {b}) 2 = 0 :=
  (regularFiber_surface_bettiNumbers hp b hy (by simp [C3, finrank_prod]) h hc).2.2.2.mpr h₁

end DegreeAndBetti

namespace PointModification

open scoped ComplexGeometry.RiemannSphere

-- The affine plane is not compact. Its exceptional curve still has square minus one.
example :
    let e := ContinuousLinearEquiv.refl ℂ (ℂ × ℂ)
    let p : ℂ × ℂ := 0
    (PointBlowup.isEmbeddedRationalCurve e p).selfIntersection
      (PointBlowup.finrank_eq_two e) = -1 :=
  PointBlowup.selfIntersection _ _

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [TopologicalSpace X] [ChartedSpace V X] [T2Space X] [IsManifold 𝓘(ℂ,V) ∞ X]
  (e : V ≃L[ℂ] ℂ × ℂ) (p : X)

example : IsProperMap (PointBlowup.blowdown e p) ∧
    IsExceptionalCurveOfFirstKind V (PointBlowup.exceptional e p) ∧
    ¬ IsMinimalSurface V (PointBlowup e p) :=
  ⟨PointBlowup.isProperMap_blowdown e p, PointBlowup.isExceptionalCurveOfFirstKind e p,
    PointBlowup.not_isMinimalSurface e p⟩

example :
    (canonicalLine V (PointBlowup e p)).picardClass =
      ((canonicalLine V X).pullback (PointBlowup.contMDiff_blowdown e p)).picardClass *
        (PointBlowup.exceptionalLine e p).picardClass := by
  rw [← (PointBlowup.canonicalIso e p).picardClass_eq, LineCocycle.picardClass_tensor]

example (n : ℕ) :
    Function.Bijective (canonicalRingPullback (PointBlowup.contMDiff_blowdown e p)) ∧
    plurigenus V (PointBlowup e p) n = plurigenus V X n ∧
    kodairaDimension V (PointBlowup e p) = kodairaDimension V X :=
  ⟨PointBlowup.canonicalRingPullback_bijective e p, PointBlowup.plurigenus_eq e p n,
    PointBlowup.kodairaDimension_eq e p⟩

end PointModification

section EffectiveDivisors

open CategoryTheory LineCocycle

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] {L : LineCocycle E X ι} {K : LineCocycle E X κ}

example :
    ∃ n, ∀ A : SheafOfModules.{0} (holomorphicStructureSheaf E X), IsCoherent A →
      ∀ q : ℕ, n ≤ q → Subsingleton (moduleCohomology A q) :=
  exists_cohomology_bound E X

example {s : L.sections} (hs : Dense {x | s.val x ≠ 0}) :
    moduleEulerChar (divisorModule s K) =
      K.holomorphicEulerChar - (L.homLine K).holomorphicEulerChar :=
  moduleEulerChar_divisorModule K hs

example [PreconnectedSpace X] {s : L.sections} (hs : s ≠ 0) :
    arithmeticGenus s = 1 - structureEulerChar E X + (L.power (-1)).holomorphicEulerChar :=
  arithmeticGenus_eq_of_ne_zero hs

example [PreconnectedSpace X] {s : L.sections} {t : K.sections} (hs : s ≠ 0) (ht : t ≠ 0) :
    arithmeticGenus (L.tensorSections K s t) =
      arithmeticGenus s - moduleEulerChar (divisorModule t (L.power (-1))) :=
  arithmeticGenus_tensorSections (L.dense_nonzero hs) (K.dense_nonzero ht)

end EffectiveDivisors

noncomputable section SmoothDivisors

open CategoryTheory LineCocycle

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M}
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ B]

variable {ι κ : Type*} {L : LineCocycle E M ι} {s : L.sections}
  (K : LineCocycle E M κ) (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  (e : E ≃ₗ[ℂ] F × ℂ) (he : Topology.IsClosedEmbedding i)
  (hd : ∀ b, Function.Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i b)) (hs : IsDefiningSection s (range i))

include he hd in
example : Epi (K.pullbackUnit hi) := K.epi_pullbackUnit hi he hd

include hs he hd in
example : divisorModule s K ≅ (holomorphicPushforward hi).obj (K.pullback hi).moduleSheaf :=
  hs.divisorModuleIso K hi he hd

variable [T2Space B]

include hs he hd in
example (q : ℕ) : moduleCohomology (divisorModule s K) q ≃ₗ[ℂ] (K.pullback hi).cohomology q :=
  hs.divisorCohomologyEquiv K hi he hd q

example (x : K.cohomology 0) :
    (K.pullback hi).cohomologyZero
      (hs.divisorCohomologyEquiv K hi he hd 0 (moduleCohomologyMap 0 (divisorProjection s K) x)) =
    K.pullbackSections hi (K.cohomologyZero x) :=
  hs.divisorCohomologyEquiv_projection_zero K hi he hd x

include hs hi he hd in
example : arithmeticGenus s = 1 - structureEulerChar F B :=
  hs.arithmeticGenus_eq_one_sub hi he hd

end SmoothDivisors

noncomputable section LerayAcyclic

open CategoryTheory Limits

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N]
  {p : M → N} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

variable (J : InjectiveResolution A) (he : ∀ n, LocallyExactOnTubes hp J n)

include he in
example (n : ℕ) : IsZero (higherDirectImage hp A (n+1)) :=
  (isZero_higherDirectImage_iff hp J n).mpr (he n)

include he in
example (q : ℕ) : moduleCohomology A q ≃ₗ[ℂ]
    moduleCohomology ((holomorphicPushforward hp).obj A) q :=
  acyclicDirectImageEquiv hp A (fun n ↦ (isZero_higherDirectImage_iff hp J n).mpr (he n)) q

include he in
example : moduleEulerChar A = moduleEulerChar ((holomorphicPushforward hp).obj A) :=
  moduleEulerChar_eq_of_acyclic hp (fun n ↦ (isZero_higherDirectImage_iff hp J n).mpr (he n))

variable {κ : Type*} (K : LineCocycle F N κ)
  [IsIso (K.pullbackUnit hp)]
  (hz : ∀ n : ℕ, IsZero (higherDirectImage hp (K.pullback hp).moduleSheaf (n+1)))

example (x : K.cohomology 0) :
    (K.pullback hp).cohomologyZero (K.acyclicPullbackEquiv hp hz 0 x) =
      K.pullbackSections hp (K.cohomologyZero x) :=
  K.acyclicPullbackEquiv_zero hp hz x

include hz in
example : (K.pullback hp).holomorphicEulerChar = K.holomorphicEulerChar :=
  K.holomorphicEulerChar_pullback_of_acyclic hp hz

end LerayAcyclic

noncomputable section HartogsCousin

open CategoryTheory Limits PointBlowup

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] {ι : Type*} (L : LineCocycle E X ι)

example (U : TopologicalSpace.Opens X) :
    Function.Bijective (L.pullbackOn (contMDiff_blowdown e a) U) :=
  PointBlowup.bijective_pullbackOn e a L U

example : IsIso (L.pullbackUnit (contMDiff_blowdown e a)) :=
  PointBlowup.isIso_pullbackUnit e a L

variable {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [T2Space M] [IsManifold 𝓘(ℂ,E) ∞ M] {p : M → X}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p) (hc : IsClosedMap p)
  (hb : ∀ z : X, (∃ x : M, p ⁻¹' {z} = {x}) ∨ HasSteinPairBasis E (p ⁻¹' {z}))

include hc hb in
example (n : ℕ) : IsZero (higherDirectImage hp (L.pullback hp).moduleSheaf (n+1)) :=
  L.isZero_higherDirectImage_pullback hp hc hb n

include hc hb in
example [IsIso (L.pullbackUnit hp)] (q : ℕ) :
    L.cohomology q ≃ₗ[ℂ] (L.pullback hp).cohomology q :=
  L.acyclicPullbackEquiv hp (L.isZero_higherDirectImage_pullback hp hc hb) q

include hc hb in
example [IsIso (L.pullbackUnit hp)] :
    (L.pullback hp).holomorphicEulerChar = L.holomorphicEulerChar :=
  L.holomorphicEulerChar_pullback_of_acyclic hp (L.isZero_higherDirectImage_pullback hp hc hb)

end HartogsCousin

noncomputable section PointBlowupCohomology

open PointBlowup CategoryTheory Limits

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (e : E ≃L[ℂ] ℂ × ℂ) (a : X) {ι : Type*} (L : LineCocycle E X ι)

example (n : ℕ) : IsZero (higherDirectImage (contMDiff_blowdown e a)
    (L.pullback (contMDiff_blowdown e a)).moduleSheaf (n+1)) :=
  PointBlowup.isZero_higherDirectImage e a L n

example {A : SheafOfModules.{0} (holomorphicStructureSheaf E (PointBlowup e a))}
    (hA : IsCoherent A) (n : ℕ) :
    IsZero (higherDirectImage (contMDiff_blowdown e a) A (n+2)) :=
  PointBlowup.isZero_higherDirectImage_add_two e a hA n

example (q : ℕ) :
    L.cohomology q ≃ₗ[ℂ] (L.pullback (contMDiff_blowdown e a)).cohomology q :=
  PointBlowup.cohomologyEquiv e a L q

example (x : L.cohomology 0) :
    (L.pullback (contMDiff_blowdown e a)).cohomologyZero
        (PointBlowup.cohomologyEquiv e a L 0 x) =
      L.pullbackSections (contMDiff_blowdown e a) (L.cohomologyZero x) :=
  PointBlowup.cohomologyEquiv_zero e a L x

example : (L.pullback (contMDiff_blowdown e a)).holomorphicEulerChar =
    L.holomorphicEulerChar :=
  PointBlowup.holomorphicEulerChar_pullback e a L

example : structureEulerChar E (PointBlowup e a) = structureEulerChar E X :=
  PointBlowup.structureEulerChar_eq e a

end PointBlowupCohomology

namespace LogarithmicPeriods

open Singular ANNS.AlgebraicTopology TopologicalSpace Metric

variable {X : Type} [TopologicalSpace X]

-- Free preceding homology permits torsion coefficients.
example [Subsingleton (FirstHomology X)] [Subsingleton (IntegralHomology X 2)] :
    Subsingleton (SingularCohomology X (ZMod 2) 2) :=
  subsingleton_singularCohomology_of_free X (ZMod 2) 1

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] {V : Opens X} {L : LineCocycle E X ι}

example [CompactSpace X] [T2Space X] [Subsingleton (IntegralHomology X 2)] :
    Module.Free ℤ (IntegralCohomology X 3) := by
  let := moduleFinite_integralHomology_compact E X 3
  exact free_integralCohomology_of_free X 2

-- Vanishing of the second Betti number suffices for a common positive power.
example [CompactSpace X] [T2Space X] (hb : bettiNumber X 2 = 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ K : LineCocycle E X ι, Nonempty (K.power n).LogAtlas := by
  obtain ⟨n, hn, h⟩ := LineCocycle.exists_uniform_logAtlas_power E X hb
  exact ⟨n, hn, fun K ↦ h K⟩

-- The integral jump maps to the restriction of the holomorphic logarithm class.
example [T2Space V] [ParacompactSpace V] {c : L.LogAtlas} {s : X → ℂ}
    (a : c.SectionLogs s V) :
    rationalToHolomorphic E V 1 (withRationalCoefficients V 1 a.singularClass) =
      holomorphicCohomologyPullback (contMDiff_subtypeVal (U := V)) 1 c.holomorphicClass :=
  (rationalToHolomorphic_integral E a.singularClass).trans a.singularToHolomorphic_singularClass

-- A double zero on a disk gives period minus two on the counterclockwise generator.
example {c : L.LogAtlas} {t : L.sections} (a : c.SectionLogs t.val V)
    {d : ℂ → X} (hd : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, E) ∞ d (ball 0 1))
    (j : C(UpperDisc.disc, V)) (hj : ∀ z, (j z).val = d z.val)
    (ht : L.orderAlong t d = 2) :
    a.periods (UpperDisc.meridian j) = -2 := by
  rw [a.periods_meridian hd j hj, ht]
  norm_num

example [PreconnectedSpace X] (h : IsAnalyticComplement E ℂ V)
    (hn : (V : Set X).Nonempty) (hb : firstBettiNumber X = 0) :
    Submodule.span ℚ (IntegralHomology.toRational V 1 '' fillingMeridians E V) = ⊤ :=
  h.span_fillingMeridians_eq_top hn hb

end LogarithmicPeriods

namespace MeridianExample

open LineCocycle TopologicalSpace

def punctured : Opens ℂ := ⟨{z | z ≠ 0}, isClosed_singleton.isOpen_compl⟩

def lines (_ : Unit) := trivial ℂ ℂ

def sectionAt (_ : Unit) : (trivial ℂ ℂ).sections :=
  ⟨id, mem_trivial_sections_iff.mpr contMDiff_id⟩

theorem locus (i : Unit) : transverseLocus lines sectionAt i = {0} := by
  ext z
  constructor
  · exact fun h ↦ eq_zero_of_mem_transverseLocus h
  · intro hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    refine ⟨fun j hj ↦ (hj (Subsingleton.elim _ _)).elim, id, rfl,
      contMDiff_id.contMDiffAt, ?_⟩
    change curveOrderAt (fun y : ℂ ↦ 1 * y) 0 = 1
    simp only [one_mul, curveOrderAt_model]
    exact (analyticAt_id (𝕜 := ℂ)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero rfl
      (by simp)

-- The punctured plane has a single component meridian generating the kernel.
example : ∃ u : FirstHomology punctured, u ∈ transverseMeridians lines sectionAt punctured () ∧
    (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(punctured, ℂ))).ker =
      AddSubgroup.closure {u} := by
  have hv (z : ℂ) : z ∈ punctured ↔ ∀ i, (sectionAt i).val z ≠ 0 :=
    ⟨fun h _ ↦ h, fun h ↦ h ()⟩
  have hd : (punctured : Set ℂ)ᶜ ⊆ closure (⋃ i, transverseLocus lines sectionAt i) := by
    rintro z hz
    exact subset_closure (mem_iUnion.mpr ⟨(), by rw [locus]; exact not_not.mp hz⟩)
  obtain ⟨u, hu, he⟩ := exists_transverseMeridians_ker (L := lines) hv ⟨1, one_ne_zero⟩
    (fun i ↦ by rw [locus]; exact isConnected_singleton) hd
  refine ⟨u (), hu (), ?_⟩
  have hr : Set.range u = {u ()} := by
    ext z
    exact ⟨by rintro ⟨⟨⟩, rfl⟩; rfl, fun h ↦ ⟨(), (Set.mem_singleton_iff.mp h).symm⟩⟩
  rw [he, hr]

end MeridianExample

namespace ComponentPeriods

open LineCocycle TopologicalSpace

variable {E J : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X] [PreconnectedSpace X] [CompactSpace X] [T2Space X]
  [Fintype J] {ι : J → Type*} {L : ∀ i, LineCocycle E X (ι i)}
  {s : ∀ i, (L i).sections} {V : Opens X}
  (hv : ∀ x, x ∈ V ↔ ∀ i, (s i).val x ≠ 0)
  (hn : (V : Set X).Nonempty)
  (hc : ∀ i, IsConnected (transverseLocus L s i))
  (hd : (V : Set X)ᶜ ⊆ closure (⋃ i, transverseLocus L s i))
  (hb : bettiNumber X 2 = 0)

include hv hn hc hd hb

-- Every choice of positive meridians agrees with an integral basis.
example [Subsingleton (FirstHomology X)] (u : J → FirstHomology V)
    (hu : ∀ i, u i ∈ transverseMeridians L s V i) :
    ∃ b : Module.Basis J ℤ (FirstHomology V), ∀ i, b i = u i := by
  obtain ⟨b, h⟩ := exists_basis_transverseMeridians hv hn hc hd hb
  exact ⟨b, fun i ↦ subsingleton_transverseMeridians hv hn hc hd hb i (h i) (hu i)⟩

-- The comparison map on the complement factors pointwise through restriction.
example [ParacompactSpace V] (hb₁ : firstBettiNumber X = 0) :
    firstBettiNumber V = (Nat.card J : ℕ∞) ∧
    ∀ x : RationalCohomology V 1, rationalToHolomorphic E V 1 x ∈
      LinearMap.range (holomorphicCohomologyPullback (contMDiff_subtypeVal (U := V)) 1) :=
  ⟨firstBettiNumber_eq_card_of_transverseLoci hv hn hc hd hb hb₁,
    exists_lift_rationalToHolomorphic hv hn hc hd hb hb₁⟩

end ComponentPeriods

namespace CrossingExample

def horizontal : Set (ℂ × ℂ) := {z | z.2 = 0}
def vertical : Set (ℂ × ℂ) := {z | z.1 = 0}

theorem horizontal_irreducible : IsIrreducibleAnalyticSubset (ℂ × ℂ) horizontal := by
  have hp : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ Prod.snd := contDiff_snd.contMDiff
  have hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (fun z : ℂ ↦ (z, (0 : ℂ))) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  apply (isAnalyticSubset_fiber hp 0).irreducible_of_range hi
  ext p
  rcases p with ⟨x, y⟩
  simp [Set.mem_range, eq_comm]

theorem vertical_irreducible : IsIrreducibleAnalyticSubset (ℂ × ℂ) vertical := by
  have hp : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ Prod.fst := contDiff_fst.contMDiff
  have hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (fun z : ℂ ↦ ((0 : ℂ), z)) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  apply (isAnalyticSubset_fiber hp 0).irreducible_of_range hi
  ext p
  rcases p with ⟨x, y⟩
  simp [Set.mem_range, eq_comm]

-- Two irreducible components remain distinct at a crossing, even with repeated factors.
example : analyticComponents (ℂ × ℂ) {z : ℂ × ℂ | z.1 ^ 2 * z.2 ^ 3 = 0} =
    {horizontal, vertical} := by
  have he : {z : ℂ × ℂ | z.1 ^ 2 * z.2 ^ 3 = 0} = horizontal ∪ vertical := by
    ext p
    simp [horizontal, vertical, mul_eq_zero, or_comm]
  rw [he]
  apply analyticComponents_union horizontal_irreducible vertical_irreducible
  · exact fun h ↦ one_ne_zero (show (1 : ℂ) = 0 from h (show ((1 : ℂ), (0 : ℂ)) ∈ horizontal from rfl))
  · exact fun h ↦ one_ne_zero (show (1 : ℂ) = 0 from h (show ((0 : ℂ), (1 : ℂ)) ∈ vertical from rfl))

end CrossingExample

namespace HypersurfaceExample

open TopologicalSpace

variable {E : Type*} {X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X] [ConnectedSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) {U : Opens B}
  (hd : IsDiscrete (U : Set B)ᶜ) (hn : (fiberTube hp.continuous U : Set X).Nonempty)
  (hb : bettiNumber X 2 = 0)

include hp hd hn hb

-- The deleted fibers can be singular and need not be reduced.
example (hb₁ : firstBettiNumber X = 0) :
    firstBettiNumber (fiberTube hp.continuous U) =
      (Nat.card (analyticComponents E (p ⁻¹' (U : Set B)ᶜ)) : ℕ∞) :=
  (isAnalyticHypersurface_fiberTube hp hd hn).firstBettiNumber_compl_eq_card
    (V := fiberTube hp.continuous U) (fun _ ↦ not_not.symm) hb hb₁

example [Subsingleton (FirstHomology X)] :
    ∃ b : Module.Basis (analyticComponents E (p ⁻¹' (U : Set B)ᶜ)) ℤ
      (FirstHomology (fiberTube hp.continuous U)), ∀ i,
        b i ∈ componentMeridians E (p ⁻¹' (U : Set B)ᶜ) (fiberTube hp.continuous U) i.val :=
  (isAnalyticHypersurface_fiberTube hp hd hn).exists_basis_componentMeridians
    (V := fiberTube hp.continuous U) (fun _ ↦ not_not.symm) hb

-- The same class restricts correctly on every compact holomorphically included fiber.
example {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hb₁ : firstBettiNumber X = 0) (a : RationalCohomology (fiberTube hp.continuous U) 1) :
    ∃ y : holomorphicCohomology E X 1, ∀ (b : U) [ChartedSpace F ↥(p ⁻¹' {b.val})]
      [CompactSpace ↥(p ⁻¹' {b.val})]
      (hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (Subtype.val : ↥(p ⁻¹' {b.val}) → X)),
      holomorphicCohomologyPullback hi 1 y =
        rationalToHolomorphic F ↥(p ⁻¹' {b.val}) 1
          (TopCat.singularCohomologyMap (TopCat.ofHom
            ⟨fiberToTube hp b, (isEmbedding_fiberToTube hp b).continuous⟩) 1 a) := by
  obtain ⟨y, hy⟩ := (isAnalyticHypersurface_fiberTube hp hd hn).exists_lift_on_maps
    (V := fiberTube hp.continuous U) (fun _ ↦ not_not.symm) hb hb₁ a
  refine ⟨y, ?_⟩
  intro b _ _ hi
  exact hy (contMDiff_fiberToTube hp b hi)

end HypersurfaceExample

namespace ComponentCountExample

open Function TopologicalSpace

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {S : Set RiemannSphere} (hs : S.Finite) (hn : S.Nonempty)
  (hd : ∀ x, p x ∉ S → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  {a : RiemannSphere} (ha : a ∉ S) (hc : IsConnected (p ⁻¹' {a}))
  (hb₁ : firstBettiNumber X = 0) (hb₂ : bettiNumber X 2 = 0)

include hp hs hn hd ha hc hb₁ hb₂

-- A smooth fiber of first Betti number one also controls the singular fibers.
example (hf : firstBettiNumber ↥(p ⁻¹' {a}) = 1) (b : RiemannSphere) :
    IsIrreducibleAnalyticSubset E (p ⁻¹' {b}) :=
  irreducible_fibers_sphere_of_firstBettiNumber_le_one hp hs hn hd ha hc hb₁ hb₂ hf.le b

end ComponentCountExample

namespace PuncturedSphereExample

-- Remove zero, one and infinity. The integral first homology is free of rank two.
example : Nonempty (Module.Basis (Fin 2) ℤ
    (FirstHomology ↥(({↑(0 : ℂ), ↑(1 : ℂ), RiemannSphere.infinity} : Set RiemannSphere)ᶜ))) := by
  let S : Set RiemannSphere := {↑(0 : ℂ), ↑(1 : ℂ), RiemannSphere.infinity}
  have hS : S.Finite := by simp [S]
  have hn : S.Nonempty := ⟨↑(0 : ℂ), by simp [S]⟩
  have hc : Nat.card S = 3 := by
    simp [S, RiemannSphere.infinity]
  have h := nonempty_basis_punctured_sphere hS hn
  rw [hc] at h
  exact h

end PuncturedSphereExample

namespace ParallelRestrictionExample

open Function TopologicalSpace

variable {E : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [PreconnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (hs : Surjective p)
  {U V : Opens B} [SecondCountableTopology U] [SecondCountableTopology V]
  (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hu : IsDiscrete (U : Set B)ᶜ) (hv : IsDiscrete (V : Set B)ᶜ)
  (hle : V ≤ U)

include hp hpr hs hd hu hv hle

-- A family specified away from extra punctures extends uniquely.
example (hn : (V : Set B).Nonempty) (n : ℕ)
    (c : parallelFiberClasses (⟨p, hp.continuous⟩ : C(X, B)) V n) :
    ∃! d : parallelFiberClasses (⟨p, hp.continuous⟩ : C(X, B)) U n,
      restrictParallel (⟨p, hp.continuous⟩ : C(X, B)) hle n d = c := by
  have h := bijective_restrictParallel_of_discrete_compl hp hpr hs hd hu hv hle hn n
  obtain ⟨d, hd'⟩ := h.surjective c
  exact ⟨d, hd', fun _ he ↦ h.injective (he.trans hd'.symm)⟩

end ParallelRestrictionExample

namespace FirstDirectImageExample

open Function TopologicalSpace

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hsurj hc

-- Every global section has a unique preimage on the total space.
example (s : moduleCohomology (holomorphicFirstDirectImage hp) 0) :
    ∃! x : holomorphicCohomology E X 1, holomorphicFirstEdge hp x = s := by
  have h := bijective_holomorphicFirstEdge_sphere hp hp.continuous.isProperMap hsurj hc
  obtain ⟨x, hx⟩ := h.surjective s
  exact ⟨x, hx, fun _ hy ↦ h.injective (hy.trans hx.symm)⟩

-- A finite frame is available at a critical value as well.
example (b : RiemannSphere) :
    ∃ V : Opens RiemannSphere, b ∈ V ∧ ∃ (I : Type) (_ : Fintype I)
      (s : I → HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) V),
        HolomorphicModule.IsFreeTuple s :=
  exists_freeTuple_holomorphicFirstDirectImage_sphere hp hsurj hc b

end FirstDirectImageExample

namespace RationalSectionsExample

open Function TopologicalSpace

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {S : Set RiemannSphere} (hs : S.Finite)
  (hd : ∀ x, p x ∉ S → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))
  (hb₁ : firstBettiNumber X = 0) (hb₂ : bettiNumber X 2 = 0)

include hsurj hc hb₁ hb₂

-- The exceptional set is allowed to be empty for a submersion.
example : ∃ L : rationalFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere))
      (⟨Sᶜ, hs.isClosed.isOpen_compl⟩ : Opens RiemannSphere) →ₗ[ℚ]
      moduleCohomology (holomorphicFirstDirectImage hp) 0, ∀ γ,
    letI := FiniteDimensional.proper ℂ E
    letI := ChartedSpace.secondCountable_of_sigmaCompact E X
    let c := rationalValues hp (⟨Sᶜ, hs.isClosed.isOpen_compl⟩ : Opens RiemannSphere) γ
    ∀ (b : RiemannSphere) (hb : b ∉ S),
        let A := regularFiberAtlas e hp b (fun x hx ↦ hd x (hx.symm ▸ hb))
        letI := A.chartedSpace
        letI : CompactSpace ↥(p ⁻¹' {b}) :=
          isCompact_iff_compactSpace.mp (hp.continuous.isProperMap.isCompact_preimage isCompact_singleton)
        holomorphicFirstValue hp A.contMDiff_val (b := b) (fun z ↦ z.property) (L γ) =
          rationalToHolomorphic F ↥(p ⁻¹' {b}) 1 (c.val ⟨b, hb⟩) :=
  (existsUnique_rationalRealization_sphere hp hs hd e hsurj hc hb₁ hb₂).exists

end RationalSectionsExample

namespace IntersectionOnSurface

open Singular

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [TopologicalSpace B] [T2Space B] [CompactSpace B]
  [ConnectedSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] {i : B → X}
  (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) (he : Topology.IsEmbedding i)
  (hd : ∀ b, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b))
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (C : IsSmoothHypersurface ℂ E (Set.range i))

include hi he hd C

example :
    (surfaceDuality X (surface_finrank e)).symm (curveClass hi) =
      integralEvaluationEquiv X 2 (C.line).firstChernLift :=
  (surfaceDuality X _).symm_apply_eq.mpr (C.surfaceDuality_firstChernLift hi he hd e).symm

example {S : Set X} (D : IsSmoothHypersurface ℂ E S) :
    D.intersectionWith hi =
      surfaceIntersectionForm X (surface_finrank e) (C.line).eulerClass (D.line).eulerClass :=
  (C.intersectionWith_eq_cup hi he hd e D).trans (surfaceIntersectionForm_comm _ _ _)

example :
    surfaceIntersectionForm X (surface_finrank e)
      (integralEvaluationEquiv X 2 (C.line).firstChernLift)
      (integralEvaluationEquiv X 2 (C.line).firstChernLift) =
        (normalLine hi).degree :=
  (C.selfIntersection_eq_cup_firstChernLift hi he hd e).symm.trans
    (C.selfIntersection_eq_degree_normal hi hd)

example :
    surfaceIntersectionForm X (surface_finrank e)
        ((canonicalLine E X).eulerClass + (C.line).eulerClass) (C.line).eulerClass =
      2 * (curveGenus B : ℤ) - 2 := by
  rw [map_add, LinearMap.add_apply, ← (canonicalLine E X).degreeOnCurve_eq_cup hi he hd e C,
    ← C.selfIntersection_eq_cup hi he hd e]
  exact C.adjunction_genus hi hd

end IntersectionOnSurface

namespace ExceptionalSummands

open RiemannSphere
open scoped ComplexGeometry.RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (hd : finrank ℂ E = 2)

include hd in
example {i : RiemannSphere → X} (C : IsExceptionalCurveOfFirstKind E i) :
    ∃ f : IntegralHomology X 2 →ₗ[ℤ] ℤ, f (curveClass C.holomorphic) = 1 :=
  Module.isUnimodular_iff.mp (C.unimodular_curveClass hd)

include hd in
example {n : ℕ} {i : Fin n → RiemannSphere → X}
    (C : ∀ a, IsExceptionalCurveOfFirstKind E (i a))
    (hdis : Pairwise fun a b ↦ Disjoint (Set.range (i a)) (Set.range (i b))) :
    n ≤ (bettiNumber X 2).toNat := by
  simpa using (card_le_bettiNumber_of_disjoint_exceptional hd C hdis).2

example (x : IntegralHomology X 2) :
    surfacePairing X hd x = 0 ↔ x ∈ Submodule.torsion ℤ (IntegralHomology X 2) := by
  rw [← ker_surfacePairing hd, LinearMap.mem_ker]

end ExceptionalSummands

namespace NormalCorrection

open ProjectiveGrowth

example {f : ℂ → ℂ} {r M : ℝ} (hr : 1 ≤ r) (n : ℕ)
    (hs : Function.support f ⊆ Metric.closedBall 0 r) (hc : ContDiff ℝ 1 f)
    (hM : 0 ≤ M) (hm : ∀ z, ‖f z‖ ≤ M * weight z ^ n) :
    ∃ u : ℂ → ℂ, ContDiff ℝ 1 u ∧ (∀ z, dbar u z = f z) ∧
      ∀ z, ‖u z‖ ≤ 2 * cauchyBound r * M * weight z ^ n :=
  exists_solution hr hs hc hM hm

variable {ι : Type} [Fintype ι] (A : Cover ι)

example : ∃ C, 1 ≤ C ∧ A.CanSplit C := A.exists_canSplit

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (J : LinearPatches A V) (P : J.NegativeNormal)

include P in
example :
    ∃ (M : ℝ) (u : ι → ℂ → V), 1 ≤ M ∧ A.Bounded 1 M u ∧
      (∀ {i z}, z ∈ A.U i → P.project i z (u i z) = 1) ∧
      ∀ {i j z}, z ∈ A.U i → z ∈ A.U j → u i z = J.move i j z (u j z) :=
  P.exists_first

include P in
example :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ} {M : ℝ} {c : ι → ι → ℂ → V}, 0 ≤ M →
      J.BoundedCocycle (n+1) M c → ∃ u, A.Bounded (n+1) (C * M) u ∧
        ∀ {i j z}, z ∈ A.U i → z ∈ A.U j → J.diff u i j z = c i j z :=
  P.exists_bound

end NormalCorrection

namespace UniformArcs

open SeriesMajorant Filter
open scoped Topology

example {M K R : ℝ} (hm : 1 ≤ M) (hk : 1 ≤ K) (hr : 1 ≤ R) :
    ∃ (a : ℕ → ℝ) (D : ℝ), Majorizes M K R a ∧ ∀ n, a n ≤ D ^ n := by
  obtain ⟨a,h⟩ := exists_majorant M K R
  obtain ⟨D,_,hb⟩ := h.geometric hm hk hr
  exact ⟨a,D,h,hb⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

example {g : V → V} {K : Set V} (hc : IsCompact K) (h : AnalyticOnNhd ℂ g K) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x ∈ K, ∃ p : FormalMultilinearSeries ℂ V V,
      HasFPowerSeriesAt (fun v ↦ g (v+x) - g x) p 0 ∧
      ∀ n : ℕ, 0 < n → ‖p n‖ ≤ D * D ^ n :=
  compact_offset_expansion hc h

example {a : ℂ → ℕ → V} {d : ℂ → ℝ} {U : Set ℂ} {p : ℂ × ℂ}
    (ho : IsOpen U) (hd : Continuous d) (hp : p.1 ∈ U) (ht : ‖p.2‖ * d p.1 < 1)
    (ha : ∀ z ∈ U, ∀ n, AnalyticAt ℂ (fun w ↦ a w n) z)
    (hb : ∀ z ∈ U, ∀ n, ‖a z n‖ ≤ d z ^ n) :
    AnalyticAt ℂ (fun w : ℂ × ℂ ↦ ∑' k, w.2 ^ k • a w.1 k) p := by
  simpa only [arc_sum] using analyticAt_arc_sum ho hd hp ht ha hb

example {a b : ℕ → V} {g : V → V} {q : FormalMultilinearSeries ℂ V V}
    (h : HasFPowerSeriesAt g q 0) (hg : g 0 = 0) {D : ℝ} (hd : 0 < D)
    (ha : ∀ n, ‖a n‖ ≤ D ^ n) (ha0 : a 0 = 0)
    (hb : ∀ n, ‖b n‖ ≤ D ^ n) (hb0 : b 0 = 0)
    (he : ∀ n, 0 < n → b n = substArc q a n) :
    ∀ᶠ t in 𝓝 (0 : ℂ), (arc b).sum t = g ((arc a).sum t) :=
  arc_eventuallyEq h hg (has_arc hd ha) ha0 (has_arc hd hb) hb0 he

end UniformArcs

namespace NormalSeriesOnLine

open ProjectiveGrowth Function Filter
open scoped Topology

variable {ι V : Type} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {A : Cover ι} {J : LinearPatches A V} (G : J.Changes) (P : J.NegativeNormal)

example : Nonempty (G.Solution P) := G.exists_solution P

variable (S : G.Solution P) {i j : ι} {z t : ℂ}

example (hi : z ∈ A.U i) (ht : ‖t‖ * (S.scale * weight z) < 1) :
    AnalyticAt ℂ (uncurry (S.value i)) (z,t) ∧
      P.project i z (fderiv ℂ (S.value i z) 0 1) = 1 :=
  ⟨S.analytic_value hi ht,S.first hi⟩

example (hi : z ∈ A.U i) (hj : z ∈ A.U j) :
    ∀ᶠ u in 𝓝 (0 : ℂ), S.value i z u = G.change i j z (S.value j z u) :=
  S.compatible hi hj

example {U : Set ℂ} (ho : IsOpen U) (hU : ∀ w ∈ U, w ≠ 0 → w⁻¹ ∈ A.U i)
    (h : 0 ∈ U) (ht : ‖t‖ < S.scale⁻¹) :
    AnalyticAt ℂ (uncurry (S.inverseValue i)) (0,t) := by
  refine S.analytic_inverseValue ho hU h ?_
  rw [← one_div,lt_div_iff₀ S.scale_pos] at ht
  simpa [weight] using ht

end NormalSeriesOnLine

namespace LocalNormalFrames

open ExceptionalNeighborhood RiemannSphere
open scoped ComplexGeometry.RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {i : RiemannSphere → X}

example (e : E ≃L[ℂ] ℂ × ℂ) (C : IsExceptionalCurveOfFirstKind E i) :
    ∃ (P : NormalProjection E i (hyperplane.power (-1))) (T : Atlas P), Nonempty T.Arcs := by
  obtain ⟨P⟩ := C.normal
  obtain ⟨T⟩ := exists_atlas e C.toIsEmbeddedRationalCurve P
  exact ⟨P,T,T.exists_arcs C.toIsEmbeddedRationalCurve⟩

variable {P : NormalProjection E i (hyperplane.power (-1))} {T : Atlas P} (S : T.Arcs)
  {a b : ↥T.centers} {z : ℂ}

example (ha : (↑z : RiemannSphere) ∈ T.patch a) (hb : (↑z : RiemannSphere) ∈ T.patch b) :
    affineProject P a.val z (T.move a b z (S.sol.coeff b z 1)) = 1 :=
  (T.project_move (p := a) (q := b) (z := z) ha hb _).trans
    (S.sol.normal (i := b) (z := z) hb)

example (ha : z ∈ T.affineCover.U a) :
    ‖affineTangent E i a.val z‖ * ProjectiveGrowth.weight z ^ 2 ≤ T.bound ^ 3 :=
  (T.good_affine ha).norm_tangent (T.size_le ha)

end LocalNormalFrames

namespace ExceptionalNeighborhoodTest

open PointBlowup
open scoped ComplexGeometry.RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  (e : E ≃L[ℂ] ℂ × ℂ) {i : RiemannSphere → X}

example (h : IsExceptionalCurveOfFirstKind E i) :
    ∃ D : PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) (PointBlowup e (0 : E)) X ∞,
      Set.range (exceptional e (0 : E)) ⊆ D.source ∧ D ∘ exceptional e (0 : E) = i := by
  obtain ⟨D,hD⟩ := ExceptionalNeighborhood.exists_neighborhood e h
  exact ⟨D,by rintro _ ⟨x,rfl⟩; exact (hD x).1,funext fun x ↦ (hD x).2⟩

example (a : X) :
    ∃ D : PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) (PointBlowup e (0 : E)) (PointBlowup e a) ∞,
      ∀ x : RiemannSphere, exceptional e (0 : E) x ∈ D.source ∧
        D (exceptional e (0 : E) x) = exceptional e a x :=
  ExceptionalNeighborhood.exists_neighborhood e (isExceptionalCurveOfFirstKind e a)

end ExceptionalNeighborhoodTest

namespace ContractionTest

open PointBlowup
open scoped ComplexGeometry.RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  (e : E ≃L[ℂ] ℂ × ℂ) {i : RiemannSphere → X}

example (C : IsExceptionalCurveOfFirstKind E i) :
    ∃ D : Contraction e i, IsProperMap D.project ∧ Function.Surjective D.project ∧
      ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ D.project ∧ D.project ⁻¹' {D.center} = Set.range i ∧
      ∀ x ∉ Set.range i, IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ D.project x := by
  obtain ⟨D⟩ := Contraction.of_exceptional e C
  exact ⟨D,D.proper,D.surjective,D.holomorphic,D.fiber_center,fun _ ↦ D.isLocalDiffeomorphAt_project⟩

example (D : Contraction e i) :
    (∀ z, D.blowupEquiv (i z) = exceptional e D.center z) ∧
      (∀ p, D.project (D.blowupEquiv.symm p) = p.base) :=
  ⟨D.blowupEquiv_curve,D.project_fromBlowup⟩

example (D : Contraction e i) :
    Function.Bijective (canonicalRingPullback D.holomorphic) ∧
    (∀ n, plurigenus E X n = plurigenus E D.Space n) ∧
    kodairaDimension E X = kodairaDimension E D.Space :=
  ⟨D.canonicalRingPullback_bijective,D.plurigenus_eq,D.kodairaDimension_eq⟩

example (a : X) (D : Contraction e i) :
    IsModificationOffFinite E (D.project ∘ blowdown e a) :=
  D.isModificationOffFinite.comp (PointBlowup.isModificationOffFinite e a)

end ContractionTest

namespace ContractionHomologyTest

open scoped ComplexGeometry.RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  {e : E ≃L[ℂ] ℂ × ℂ} {i : RiemannSphere → X} (D : Contraction e i)

example [SecondCountableTopology X] :
    Function.Bijective (FirstHomology.map D.projection) ∧
      Function.Surjective (IntegralHomology.map D.projection 2) ∧
      LinearMap.ker (IntegralHomology.map D.projection 2) = Submodule.span ℤ {curveClass D.curve.holomorphic} :=
  ⟨D.bijective_firstHomology_map,D.surjective_map_two,D.ker_map_two⟩

attribute [local instance high] Prod.instModule in
example [ParacompactSpace X] [SecondCountableTopology X] :
    ∃ φ : IntegralHomology X 2 ≃ₗ[ℤ] (IntegralHomology D.Space 2 × ℤ),
      φ D.exceptionalClass = (0,1) ∧ ∀ x, (φ x).1 = IntegralHomology.map D.projection 2 x :=
  ⟨D.homologyEquiv,D.homologyEquiv_class,fun _ ↦ rfl⟩

example [CompactSpace X] :
    firstBettiNumber X = firstBettiNumber D.Space ∧
    bettiNumber X 2 = bettiNumber D.Space 2 + 1 ∧
    (bettiNumber D.Space 2).toNat < (bettiNumber X 2).toNat :=
  ⟨D.compact_firstBettiNumber,D.compact_bettiNumber_two,D.decreases⟩

example [CompactSpace X] (e : E ≃L[ℂ] ℂ × ℂ) (C : IsExceptionalCurveOfFirstKind E i) :
    ∃ D : Contraction e i, (bettiNumber D.Space 2).toNat + 1 = (bettiNumber X 2).toNat := by
  obtain ⟨D⟩ := (Contraction.nonempty_iff e).mpr C
  exact ⟨D,D.toNat_bettiNumber_two.symm⟩

end ContractionHomologyTest

namespace MinimalModelTest

open scoped ComplexGeometry.RiemannSphere
open PointBlowup

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [CompactSpace X]

example (hd : Module.finrank ℂ E = 2) :
    ∃ M : MinimalModel E X, IsMinimalSurface E M.Space ∧
      IsProperMap M.projection ∧ Function.Surjective M.projection ∧
      ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ M.projection ∧
      IsBlowdownSequence E M.steps M.projection ∧ M.steps ≤ (bettiNumber X 2).toNat := by
  obtain ⟨M⟩ := nonempty_minimalModel (X := X) hd
  exact ⟨M,M.minimal,M.proper,M.surjective,M.holomorphic,M.sequence,M.steps_le⟩

example (hd : Module.finrank ℂ E = 2) :
    ∃ M : MinimalModel E X, firstBettiNumber X = firstBettiNumber M.Space ∧
      bettiNumber X 2 = bettiNumber M.Space 2 + M.steps ∧
      Function.Bijective (canonicalRingPullback M.holomorphic) ∧
      (∀ m, plurigenus E X m = plurigenus E M.Space m) ∧
      kodairaDimension E X = kodairaDimension E M.Space := by
  obtain ⟨M,_,_,h₁,h₂,_,hr,_,hp,hk⟩ := exists_minimalModel (X := X) hd
  exact ⟨M,h₁,h₂,hr,hp,hk⟩

example (M : MinimalModel E X) (n : ℕ) (s : canonicalPower E X (n : ℤ)) :
    M.canonicalRingEquiv.symm (canonicalTerm n s) =
      canonicalTerm n ((M.canonicalPowerEquiv n).symm s) :=
  M.canonicalRingEquiv_symm_term n s

example (M : MinimalModel E X) (hb : bettiNumber X 2 = 0) :
    ∃ φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ M.Space, (φ : X → M.Space) = M.projection := by
  have ht := M.steps_le
  rw [hb,ENat.toNat_zero] at ht
  exact M.exists_equiv_of_minimal (M.minimal_iff_steps_eq_zero.mpr (Nat.eq_zero_of_le_zero ht))

example (e : E ≃L[ℂ] ℂ × ℂ) (a : X) (M : MinimalModel E X) :
    IsBlowdownSequence E (M.steps + 1) (M.projection ∘ blowdown e a) :=
  (M.precompose (isPointBlowdown e a)).sequence

end MinimalModelTest

namespace ExceptionalDisjointTest

open scoped ComplexGeometry.RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [ConnectedSpace X] {i j : RiemannSphere → X}

example (C : IsExceptionalCurveOfFirstKind E i) (D : IsExceptionalCurveOfFirstKind E j)
    (hd : finrank ℂ E = 2) (hne : range i ≠ range j)
    {s : ((canonicalLine E X).power 12).sections} (hs : s ≠ 0) :
    Disjoint (range i) (range j) :=
  C.disjoint_of_section D hd (by decide) hs hne

variable [CompactSpace X]

example (C : IsExceptionalCurveOfFirstKind E i) (D : IsExceptionalCurveOfFirstKind E j)
    (hd : finrank ℂ E = 2) (hk : 0 ≤ kodairaDimension E X)
    (h : (range i ∩ range j).Nonempty) : range i = range j := by
  obtain ⟨x,hx,hy⟩ := h
  exact C.range_eq_of_mem D hd (kodairaDimension_nonneg_iff.mp hk) hx hy

example (h : IsMinimalSurface E X) (hk : kodairaDimension E X ≠ ⊥)
    (C : IsEmbeddedRationalCurve E i) : C.selfIntersection h.dimension ≤ -2 := by
  have hc := h.canonical_nonneg C.holomorphic C.embedding C.immersion hk
  have ha := C.adjunction_degree h.dimension
  omega

end ExceptionalDisjointTest

namespace MinimalComparisonTest

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [ConnectedSpace X] [CompactSpace X]

example (hk : kodairaDimension E X ≠ ⊥) (hd : finrank ℂ E = 2) :
    ∃ M : MinimalModel E X, ∀ N : MinimalModel E X, M.steps = N.steps ∧
      ∃! φ : M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ N.Space, ∀ x, φ (M.projection x) = N.projection x :=
  exists_minimalModel_with_comparison hk hd

example (M : MinimalModel E X) (hk : kodairaDimension E X ≠ ⊥)
    {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
    {q : X → Y} (hq : IsPointBlowdown E q) :
    1 ≤ M.steps ∧ ∃! r : Y → M.Space,
      IsBlowdownSequence E (M.steps - 1) r ∧ r ∘ q = M.projection :=
  M.existsUnique_factor hk (.one hq)

example (M N : MinimalModel E X) (hk : kodairaDimension E X ≠ ⊥) (x y : X) :
    M.projection x = M.projection y ↔ N.projection x = N.projection y :=
  M.projection_eq_iff N hk x y

example (M : MinimalModel E X) (hk : kodairaDimension E X ≠ ⊥)
    {φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ X} (h : M.descendEquiv M hk φ = Diffeomorph.refl _ _ ∞) :
    φ = Diffeomorph.refl _ _ ∞ :=
  M.injective_descendEquiv M hk (h.trans (M.descendEquiv_refl hk).symm)

end MinimalComparisonTest

namespace StrictTransformTest

open RiemannSphere PointBlowup
open scoped RiemannSphere

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  {ι : Type*} {L : LineCocycle E X ι} (s : L.sections)
  (hs : L.multiplicityAt s a ≠ ⊤)

example : {p | (strictTransform e a s hs).val p = 0} =
    closure (blowdown e a ⁻¹' ({x | s.val x = 0} \ {a})) :=
  strictTransform_zeroSet e a s hs

example (p : PointBlowup e a) :
    (strictTransform e a s hs).val p * (exceptionalSection e a).val p ^
      (L.multiplicityAt s a).toNat = s.val (blowdown e a p) :=
  strictTransform_mul e a s hs p

example : CurveDivisor.degree (tangentDivisor e a s hs) =
    (L.multiplicityAt s a).toNat :=
  tangentDivisor_degree e a s hs

example (T : Finset RiemannSphere) :
    ∑ b ∈ T, (strictTransformLine e a s).multiplicityAt
      (strictTransform e a s hs) (exceptional e a b) ≤ L.multiplicityAt s a :=
  sum_multiplicityAt_exceptional_le e a s hs T

end StrictTransformTest

namespace TransformOfCurveTest

open PointBlowup LineCocycle
open Classical

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [ConnectedSpace B] [T2Space B] {f : B → X} (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ f)
  (hn : ∃ y, f y ≠ a)
  (he : Topology.IsEmbedding f) (hd : ∀ b, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) f b))
  {S : Set X} (D : IsSmoothHypersurface ℂ E S)

example {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
    (s : L.sections) (t : K.sections) :
    (L.tensor K).multiplicityAt (L.tensorSections K s t) a =
      L.multiplicityAt s a + K.multiplicityAt t a :=
  multiplicityAt_tensorSections e s t a

example :
    ∃! g : B → PointBlowup e a, ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ g ∧ blowdown e a ∘ g = f :=
  existsUnique_curveLift e a hf hn

example {b : B} (hb : f b = a) :
    (centerLine e a hf hn).vanishingOrder (centerSection e a hf hn) b = 1 ↔
      Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) f b) :=
  centerOrder_eq_one_iff e a hf hn hb

example :
    (smooth_strictTransform e a D).intersectionWith (contMDiff_curveLift e a hf hn) =
      D.intersectionWith hf - if a ∈ S ∩ range f then 1 else 0 :=
  intersectionWith_strictTransform e a hf hn he hd D

example (h : ¬ range f ⊆ S) (ha : a ∈ S ∩ range f) :
    Disjoint (strictTransformSet e a S) (strictTransformSet e a (range f)) ↔
      D.intersectionWith hf = 1 :=
  disjoint_strictTransformSet_iff e a hf hn he hd D h ha

end TransformOfCurveTest

namespace SurfaceIntersectionTest

open LineCocycle PointBlowup
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X]
  {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  (s : L.sections) (t : K.sections)
  (hd : finrank ℂ E = 2)

example : (strictTransformLine e a s).intersectionNumber (finrank_eq_two e)
    (strictTransformLine e a t) = L.intersectionNumber (finrank_eq_two e) K -
      (L.multiplicityAt s a).toNat * ((K.multiplicityAt t a).toNat : ℤ) :=
  intersectionNumber_strictTransformLine e a s t

example :
    (canonicalLine E (PointBlowup e a)).intersectionNumber hd (strictTransformLine e a s) +
      (strictTransformLine e a s).intersectionNumber hd (strictTransformLine e a s) =
      (canonicalLine E X).intersectionNumber hd L + L.intersectionNumber hd L -
        (L.multiplicityAt s a).toNat * (((L.multiplicityAt s a).toNat : ℤ) - 1) :=
  adjunction_strictTransformLine e a s

example {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ,E) ∞ Y] [CompactSpace Y] {f : Y → X} (hf : IsModificationOffFinite E f) :
    (L.pullback hf.holomorphic).intersectionNumber hd (K.pullback hf.holomorphic) =
      L.intersectionNumber hd K :=
  hf.intersectionNumber_pullback hd L K

example (M : MinimalModel E X) :
    canonicalSquare (E := E) M.Space hd = canonicalSquare (E := E) X hd + (M.steps : ℤ) :=
  M.canonicalSquare_eq hd

end SurfaceIntersectionTest

section CurveVanishing

open CategoryTheory LineCocycle
open scoped RiemannSphere

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [CompactSpace B] [T2Space B]

example : ∃ f : B → RiemannSphere, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ f ∧
    ∀ y, (f ⁻¹' {y}).Finite := exists_finite_sphere_map B

example {A : SheafOfModules.{0} (holomorphicStructureSheaf ℂ B)} (h : IsCoherent A) :
    Subsingleton (moduleCohomology A 2) := h.subsingleton_cohomology_curve 2 le_rfl

variable [ConnectedSpace B] {ι κ : Type*} (L : LineCocycle ℂ B ι) (K : LineCocycle ℂ B κ)

example : L.holomorphicEulerChar = L.degree + 1 - curveGenus B :=
  L.holomorphicEulerChar_curve

example {s : L.sections} (hs : s ≠ 0) : moduleEulerChar (divisorModule s K) = L.degree :=
  L.moduleEulerChar_divisorModule_curve K hs

end CurveVanishing

section SurfaceRR

open LineCocycle

variable {E X : Type} {ι κ τ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] (h : finrank ℂ E = 2)
  (L : LineCocycle E X ι) (K : LineCocycle E X κ)

example (hd : L.picardClass ∈ PicardGroup.riemannRochSubgroup h) :
    2 * (L.holomorphicEulerChar - structureEulerChar E X) =
      L.intersectionNumber h L - (canonicalLine E X).intersectionNumber h L :=
  L.surfaceRiemannRoch_of_mem h hd

variable {L} {s : L.sections}
  {B : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] {i : B → X}
  (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) (he : Topology.IsEmbedding i)
  (hd : ∀ b, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b))
  (hs : IsDefiningSection s (range i))

include hi he hd hs in
example : L.picardClass ∈ PicardGroup.riemannRochSubgroup h :=
  hs.mem_riemannRochSubgroup h hi he hd

include hi he hd hs in
example {t : K.sections} (ht : Dense {x | t.val x ≠ 0}) :
    arithmeticGenus (K.tensorSections L t s) =
      arithmeticGenus t + arithmeticGenus s + K.intersectionNumber h L - 1 :=
  arithmeticGenus_add_of_mem h ht hs.dense_ne_zero (hs.mem_riemannRochSubgroup h hi he hd)

open PointBlowup

example (e : E ≃L[ℂ] ℂ × ℂ) (a : X) :
    arithmeticGenus ((exceptionalLine e a).powSection (exceptionalSection e a) 2) = -2 := by
  have hg := arithmeticGenus_exceptionalSection_pow e a 2
  norm_num at hg
  omega

end SurfaceRR

noncomputable section VerticalContact

open Filter
open scoped Topology

variable {F G : ℂ × ℂ → ℂ} {m j : ℕ} {z : ℂ}

example (h : AnalyticAt ℂ F (0,0)) (ho : verticalOrder F (0,0) = ↑(m+1 : ℕ)) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧
      IsVerticallyCentered (fun p ↦ F (p.1,φ p.1+p.2)) m :=
  exists_verticallyCentered h ho

variable (h : IsVerticallyCentered F m)

include h in
example (hj : j < m) (hc : verticalContact F j ≠ ⊤) :
    ∀ᶠ p in 𝓝[≠] ((0,0) : ℂ × ℂ), verticalOrder F p < ↑(m+1 : ℕ) :=
  h.eventually_verticalOrder_lt hj hc

include h in
example (ht : IsPlaneTransformAt F G (m+1) z)
    (ho : ↑(m+1 : ℕ) ≤ verticalOrder G (0,z)) : z = 0 :=
  ht.slope_eq_zero h ho

include h in
example (ht : IsPlaneTransformAt F G (m+1) 0)
    (ho : ↑(m+1 : ℕ) ≤ verticalOrder G (0,0)) (hj : j < m)
    {k : ℕ} (hk : verticalContact F j = k) :
    IsVerticallyCentered G m ∧ ∃ l < k, verticalContact G j = l :=
  ⟨ht.isVerticallyCentered h ho, ht.exists_lt_contact h.analytic (by omega) hk⟩

end VerticalContact

noncomputable section AdaptedBlowup

open LineCocycle PointBlowup Filter
open scoped Topology

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  {L : LineCocycle E X ι} {s : L.sections} {φ : ℂ × ℂ → X} {F : ℂ × ℂ → ℂ}
  (e : E ≃L[ℂ] ℂ × ℂ) (a : X)

example (hφ : IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞ φ 0) (h0 : φ 0 = a)
    {p : PointBlowup e a} (hp : blowdown e a p = a) :
    ∃ (d : Bool) (b : ℂ) (ψ : ℂ × ℂ → PointBlowup e a),
      (d = true → b = 0) ∧ ψ (0,b) = p ∧
      IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞ ψ (0,b) ∧
      blowdown e a ∘ ψ =ᶠ[𝓝 (0,b)] φ ∘ model d :=
  exists_adapted_chart e a hφ h0 hp

example (s : L.sections) : IsOpen {x | HasSmoothSupportAt s x} :=
  isOpen_hasSmoothSupportAt s

example (h : IsPlaneEquation s φ F 0) :
    L.orderAlong s (fun z ↦ φ (0,z)) = verticalOrder F (0,0) :=
  h.orderAlong_axis

example (h : IsPlaneEquation s φ F 0) {m : ℕ} (hv : verticalOrder F (0,0) = ↑(m+1 : ℕ)) :
    ∃ (ψ : ℂ × ℂ → X) (G : ℂ × ℂ → ℂ), ψ 0 = φ 0 ∧
      IsPlaneEquation s ψ G 0 ∧ IsVerticallyCentered G m :=
  h.exists_centered hv

example (h : IsPlaneEquation s φ F 0) {m : ℕ} (hc : IsVerticallyCentered F m)
    (hn : ¬ HasSmoothSupportAt s (φ 0)) :
    ∃ j < m, verticalContact F j ≠ ⊤ :=
  h.exists_contact_of_not_smooth hc hn

end AdaptedBlowup

noncomputable section FiniteSupport

open CategoryTheory Limits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)} {S : Set M}

example (x : M) (f : A ⟶ B) (v : moduleStalk B x) :
    moduleStalkMap x (cokernel.π f) v = 0 ↔ ∃ w, moduleStalkMap x f w = v :=
  exact_cokernel_moduleStalkMap x f v

example (h : HasDiscreteStalkSupport A) (q : ℕ) :
    Subsingleton (moduleCohomology A (q + 1)) :=
  h.subsingleton_moduleCohomology q

example [T1Space M] (hf : S.Finite) (h : ∀ x ∉ S, Subsingleton (moduleStalk A x)) :
    moduleCohomology A 0 ≃ₗ[ℂ] (∀ x : S, moduleStalk A x.val) :=
  (hasDiscreteStalkSupport_of_finite hf h).germsEquiv h

example [T2Space M] [CompactSpace M] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
    (hc : IsCoherent A) (hf : S.Finite) (h : ∀ x ∉ S, Subsingleton (moduleStalk A x)) :
    moduleEulerChar A = ∑ᶠ x : M, (finrank ℂ (moduleStalk A x) : ℤ) := by
  have := hc.finiteDimensional_cohomology 0
  exact moduleEulerChar_eq_sum_stalk hf h

end FiniteSupport

noncomputable section IntersectionLength

open LineCocycle CategoryTheory

variable {E ι κ ν : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections} {t : K.sections} (A : LineCocycle E M ν) (x : M)

example : localIntersection s t x = localIntersection t s x :=
  localIntersection_comm s t x

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

example : moduleStalk (intersectionModule s t A) x ≃ₗ[ℂ]
    ↥(holomorphicGerms E x) ⧸ Ideal.span {sectionGerm s x,sectionGerm t x} :=
  intersectionStalkEquiv s t A x

example [T1Space M] (h : IsolatedCommonZeroAt s t x) (d : 2 ≤ finrank ℂ E) :
    Function.Injective (moduleStalkMap x (divisorContract s t A)) :=
  h.injective_divisorContract A d

variable [T2Space M] [CompactSpace M]

example (hf : (commonZeros s t).Finite) :
    FiniteDimensional ℂ (IntersectionAlgebra s t x) :=
  finiteDimensional_intersectionAlgebra x hf

example (hf : (commonZeros s t).Finite) :
    0 < localIntersection s t x ↔ s.val x = 0 ∧ t.val x = 0 := by
  have := finiteDimensional_intersectionAlgebra x hf
  exact localIntersection_pos_iff s t x

example (hf : (commonZeros s t).Finite) (d : 2 ≤ finrank ℂ E) :
    moduleEulerChar (divisorModule s A) - moduleEulerChar (divisorModule s (K.homLine A)) =
      ∑ᶠ y : M, (localIntersection s t y : ℤ) :=
  moduleEulerChar_sub_eq_sum_localIntersection A hf d

end IntersectionLength

noncomputable section LocalMultiplicity

open LineCocycle

variable {E ι κ ν : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ} {N : LineCocycle E M ν}
  {x : M} {s : L.sections} {t : K.sections} {u : N.sections}

example (h : IsolatedCommonZeroAt s t x) :
    FiniteDimensional ℂ (IntersectionAlgebra s t x) :=
  h.finiteDimensional

example (e : E ≃L[ℂ] ℂ × ℂ) (hx : x ∈ commonZeros s t) :
    localIntersection s t x = 1 ↔
      Function.Injective ((sectionDifferential s x).prod (sectionDifferential t x)) :=
  localIntersection_eq_one_iff e hx.1 hx.2

example [CompactSpace M] (e : E ≃L[ℂ] ℂ × ℂ)
    (hi : ∀ y ∈ commonZeros s t,
      Function.Injective ((sectionDifferential s y).prod (sectionDifferential t y))) :
    (commonZeros s t).Finite :=
  finite_commonZeros_of_transverse e hi

example [T1Space M] (d : 2 ≤ finrank ℂ E)
    (ht : IsolatedCommonZeroAt s t x) (hu : IsolatedCommonZeroAt s u x) :
    localIntersection s (K.tensorSections N t u) x =
      localIntersection s t x + localIntersection s u x :=
  localIntersection_tensor_right d ht hu

example [T1Space M] (d : 2 ≤ finrank ℂ E)
    (h : IsolatedCommonZeroAt s t x) (m n : ℕ) :
    localIntersection (L.powSection s m) (K.powSection t n) x =
      m * n * localIntersection s t x :=
  localIntersection_pow d h m n

example [T2Space M] [SecondCountableTopology M]
    {A : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
    (ha : IsCoherent A) (hc : IsCompact (Oka.Grauert.moduleSupport A)) (q : ℕ) :
    FiniteDimensional ℂ (moduleCohomology A q) :=
  ha.finiteDimensional_cohomology_of_compactSupport hc q

end LocalMultiplicity

noncomputable section CurveGermLength

open LineCocycle

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {b : B} {f : B → ℂ}

example (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f b) (hn : curveOrderAt f b ≠ ⊤) :
    finrank ℂ (↥(holomorphicGerms ℂ b) ⧸ Ideal.span {holomorphicGerms.ofFun hf}) =
      (curveOrderAt f b).toNat :=
  holomorphicGerms.finrank_quotient_ofFun hf hn

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {ι κ ν : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ} {A : LineCocycle E M ν}
  {s : L.sections} {t : K.sections} {w : A.sections} {i : B → M}
  (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) (hs : IsDefiningSection s (range i))
  (he : Topology.IsEmbedding i) (e : E ≃ₗ[ℂ] ℂ × ℂ) (hd : Function.Injective
    (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b))

include hs he

example : IsolatedCommonZeroAt s t (i b) ↔
    (K.pullback hi).vanishingOrder (K.pullbackSections hi t) b ≠ ⊤ :=
  hs.isolatedCommonZeroAt_iff hi he

include e hd

example : IntersectionAlgebra s t (i b) ≃ₐ[ℂ]
    ↥(holomorphicGerms ℂ b) ⧸ Ideal.span {sectionGerm (K.pullbackSections hi t) b} :=
  hs.intersectionRestrictionEquiv hi he hd t

example (h : IsolatedCommonZeroAt s t (i b)) :
    localIntersection s t (i b) =
      ((K.pullback hi).vanishingOrder (K.pullbackSections hi t) b).toNat :=
  hs.localIntersection_eq_vanishingOrder hi he hd h

example [T1Space M] (h : IsolatedCommonZeroAt s t (i b)) (m : ℕ)
    (hw : ∃ v : holomorphicGerms E (i b), IsUnit v ∧
      sectionGerm w (i b) = sectionGerm s (i b) ^ m * v) :
    localIntersection w t (i b) =
      m * ((K.pullback hi).vanishingOrder (K.pullbackSections hi t) b).toNat :=
  hs.localIntersection_of_power_germ hi e he hd h hw

end CurveGermLength

noncomputable section DirectImageStalks

open holomorphicGerms

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M} {x : M}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  (A : SheafOfModules.{0} (holomorphicStructureSheaf F B))

example (hc : IsClosedMap i) : Function.Injective (directStalkMap hi A x) :=
  injective_directStalkMap hi A hc x

variable [T2Space B] (hc : IsClosedMap i) (hf : (i ⁻¹' {x}).Finite)

example : moduleStalk ((holomorphicPushforward hi).obj A) x ≃ₗ[ℂ]
    (∀ a : ↥(i ⁻¹' {x}), moduleStalk A a.val) :=
  directStalkEquiv hi A hc hf

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ B]
  {κ : Type*} (K : LineCocycle E M κ)

example : moduleStalk (K.pullbackQuotient hi) x ≃ₗ[ℂ] fiberQuotient hi x :=
  K.pullbackQuotientStalkEquiv hi hc hf

example : Function.Surjective (fiberPullback hi x) ↔ Subsingleton ↥(i ⁻¹' {x}) ∧
    ∀ b, i b = x → Function.Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i b) :=
  surjective_fiberPullback_iff hi x

include hc hf in
example : Subsingleton (moduleStalk (K.pullbackQuotient hi) x) ↔
    Subsingleton ↥(i ⁻¹' {x}) ∧
      ∀ b, i b = x → Function.Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i b) :=
  K.subsingleton_pullbackQuotient_stalk_iff hi hc hf

example [T2Space M] (hp : IsProperMap i) :
    IsCoherent (K.pullbackQuotient hi) :=
  K.isCoherent_pullbackQuotient hi hp

end DirectImageStalks

noncomputable section IsolatedFiberQuotients

open holomorphicGerms

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M} {x : M}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i) (hf : (i ⁻¹' {x}).Finite)

include hf in
example [FiniteDimensional ℂ (fiberQuotient hi x)] :
    Nat.card ↥(i ⁻¹' {x}) ≤ finrank ℂ (fiberQuotient hi x) + 1 :=
  card_le_finrank_fiberQuotient_add_one hi hf

include hf in
example [FiniteDimensional ℂ (fiberQuotient hi x)] (hn : (i ⁻¹' {x}).Nonempty) :
    Nat.card ↥(i ⁻¹' {x}) = finrank ℂ (fiberQuotient hi x) + 1 ↔ ExtendsEqualValues hi x :=
  card_eq_finrank_fiberQuotient_add_one_iff hi hf hn

example [IsManifold 𝓘(ℂ,F) ∞ B] (b : B) (h : ExtendsEqualValues hi (i b)) :
    Function.Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i b) :=
  h.injective_mfderiv hi

variable [T2Space M] [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℂ E]

example {A : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
    (hA : IsCoherent A) {U : TopologicalSpace.Opens M} (hx : x ∈ U)
    (h : ∀ y ∈ U, y ≠ x → Subsingleton (moduleStalk A y)) :
    FiniteDimensional ℂ (moduleStalk A x) :=
  hA.finiteDimensional_moduleStalk_of_isolated hx h

open scoped Topology

include hf in
example [T2Space B] [IsManifold 𝓘(ℂ,F) ∞ B] [FiniteDimensional ℂ F]
    (hp : IsProperMap i)
    (ho : ∀ᶠ y in 𝓝[≠] x, Subsingleton ↥(i ⁻¹' {y}) ∧
      ∀ b, i b = y → Function.Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i b)) :
    FiniteDimensional ℂ (fiberQuotient hi x) :=
  finiteDimensional_fiberQuotient_of_isolated hi hp hf ho

end IsolatedFiberQuotients

noncomputable section DivisorLines

open CategoryTheory LineCocycle TopologicalSpace holomorphicGerms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
  {ι κ : Type*} {L : LineCocycle E M ι} (s : L.sections) (K : LineCocycle E M κ)
  {x : M} {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

example (φ : A ⟶ B) (u : holomorphicGerms E x) (v : moduleStalk A x) :
    moduleStalkMap x φ (u • v) = u • moduleStalkMap x φ v :=
  moduleStalkMap_smul φ u v

example (u v : holomorphicGerms E x) :
    divisorGerm s K x (u*v) = u • divisorGerm s K x v :=
  divisorGerm_mul x K s u v

example : IsDivisorLine s (divisorModule s K) :=
  isDivisorLine_divisorModule K s

example (h : IsDivisorLine s A) : moduleCohomology A 0 ≃ (divisorStructureModule s ⟶ A) :=
  h.sectionEquiv

example (h : IsDivisorLine s A) (u : moduleCohomology A 0) :
    IsIso (h.sectionMap u) ↔ ∀ y, IsDivisorGenerator s (cohomologyZeroGerm A y u) :=
  h.isIso_sectionMap_iff u

example (hx : s.val x = 0) : divisorOne s ≠ 0 := divisorOne_ne_zero s hx

example (h : IsDivisorLine s A) :
    Nonempty (divisorStructureModule s ≅ A) ↔
      ∃ u : moduleCohomology A 0, ∀ y, IsDivisorGenerator s (cohomologyZeroGerm A y u) :=
  h.trivial_iff

end DivisorLines

noncomputable section DivisorRestriction

open CategoryTheory LineCocycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
  {ι κ : Type*} {L : LineCocycle E M ι} {s : L.sections} (K : LineCocycle E M κ)
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  (F : DivisorFrames s A) (G : DivisorFrames s B)
  {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] {p : C → M}
  (hp : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ p) (hz : ∀ y, s.val (p y) = 0)

example (h : IsDivisorLine s A) : LineCocycle ℂ C M := h.frames.pullback hp hz

example (u : moduleCohomology A 0) (y : C) :
    (F.pullbackSections hp hz u).val y ≠ 0 ↔
      IsDivisorGenerator s (cohomologyZeroGerm A (p y) u) :=
  F.pullbackSections_ne_zero_iff hp hz u y

example (φ : A ⟶ B) (u : moduleCohomology A 0) :
    (F.pullbackMap hp hz G φ).mapSections (F.pullbackSections hp hz u) =
      G.pullbackSections hp hz (moduleCohomologyMap 0 φ u) :=
  F.pullbackMap_sections hp hz G φ u

example (H : DivisorFrames s (divisorModule s K)) (u : K.cohomology 0) :
    (H.ambientIso hp hz).hom.mapSections (K.pullbackSections hp (K.cohomologyZero u)) =
      H.pullbackSections hp hz (moduleCohomologyMap 0 (divisorProjection s K) u) :=
  H.ambientIso_sections hp hz u

variable [IsManifold 𝓘(ℂ) ∞ C] [T2Space C] [CompactSpace C] [ConnectedSpace C]

example (e : A ≅ B) : F.degreeOnCurve hp hz = G.degreeOnCurve hp hz :=
  F.degreeOnCurve_eq hp hz G e

example (H : DivisorFrames s (divisorModule s K)) :
    H.degreeOnCurve hp hz = K.degreeOnCurve hp :=
  H.degreeOnCurve_divisorModule hp hz

end DivisorRestriction

namespace IntegralSectionExample

open Function

open DirectImage

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hsurj hc

-- A single section works even at the critical values. The first Betti
-- number of the total space is unrestricted.
example (h₂ : bettiNumber X 2 = 0) (a : RiemannSphere) :
    ∃ γ : integralFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) ⊤,
      ∀ b : RiemannSphere, holomorphicFirstReducedValue hp b
        (integralFirstToHolomorphic hp γ) ≠ 0 := by
  obtain ⟨_, _, _, γ, _, _, _, _, h⟩ :=
    exists_integralFirstToHolomorphic_sphere hp hsurj hc h₂ a
  exact ⟨γ, fun b ↦ (h b).2.1⟩

omit hsurj hc in
-- An irrational twist of a nonzero rational class is nontrivial.
example {r : ℝ} (hr : Irrational r) {u : RationalCohomology X 1} (hu : u ≠ 0) :
    PicardGroup.exponentialClass ((r : ℂ) • rationalToHolomorphic E X 1 u) ≠ 1 := by
  simpa only [pow_one] using
    PicardGroup.exponentialClass_irrational_pow_ne_one E hr hu (n := 1) Nat.one_pos

end IntegralSectionExample

namespace FiberComparisonExample

open Function TopologicalSpace

open DirectImage

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hsurj hc

-- Work on the fiber divisor without reducing it.
example (h₂ : bettiNumber X 2 = 0) :
    ∃ β : holomorphicCohomology E X 1, ∀ b : RiemannSphere,
      holomorphicFiberRestriction hp b 1 β ≠ 0 := by
  obtain ⟨_, β, _, h⟩ := exists_integralFiberClass_sphere hp hsurj hc h₂
  exact ⟨β, fun b ↦ (h b).2.1⟩

-- Local frames of rank one suffice. No choice of a global frame is assumed.
example {ι : Type*} (H : HolomorphicModule.FrameCover (holomorphicFirstDirectImage hp) ι)
    (h₂ : bettiNumber X 2 = 0) :
    ∃ γ : integralFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) ⊤,
      HolomorphicModule.IsFrame (holomorphicFirstDirectImage hp)
        (U := ⊤) (moduleCohomologyZero _ (integralFirstToHolomorphic hp γ)) := by
  obtain ⟨γ, hγ, _⟩ := exists_integralFrame_sphere hp hsurj hc H h₂
  exact ⟨γ, hγ⟩

end FiberComparisonExample

namespace TubeRestrictionExample

open Function TopologicalSpace

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)

variable [ConnectedSpace M] [SecondCountableTopology M] [Nontrivial B]
  (hc : ∀ y, (∀ x, p x = y → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {y}))

include hpr hs hc

-- No regularity is needed at the selected point.
example {U : Opens B} [PreconnectedSpace U] (a : U)
    {s t : integralFirstSections (⟨p, hp.continuous⟩ : C(M, B)) U}
    (h : integralFirstValue (⟨p, hp.continuous⟩ : C(M, B)) hpr a.val a.property s =
      integralFirstValue (⟨p, hp.continuous⟩ : C(M, B)) hpr a.val a.property t) :
    s = t :=
  injective_integralFirstValue_curve hp hpr hs hc a h

-- On a regular fiber the assertion also holds in singular cohomology.
example {U : Opens B} (e : ↥U ≃ₜ ℂ) (b : U)
    (hd : ∀ x, p x ∈ U → p x ≠ b.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (a : U) (ha : ∀ x, p x = a.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) :
    Injective (RationalCohomology.pullback (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a) 1) :=
  injective_rationalPullback_tube_curve hp hpr hs e b hd a ha hc

end TubeRestrictionExample

namespace FiberCoefficientExample

open TopologicalSpace

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T1Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (b : B)
  {D : Opens B} (hb : b ∈ D)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [PreconnectedSpace M]
  (hn : ∃ x, p x ≠ b)
  [T2Space M] (hpr : IsProperMap p)
  {I : Type} [Fintype I] {s : I → HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) D}

include hn hpr in
-- Multiplicities are retained. The point may be a critical value.
example (hs : HolomorphicModule.IsFreeTuple s) (f : I → HolomorphicFunction ℂ D)
    (he : localFiberValue hp b hb (∑ i, f i • s i) = 0) (j : I) :
    f j ⟨b, hb⟩ = 0 :=
  coeff_zero_of_localFiberValue hp b hb hn hpr hs f he j

end FiberCoefficientExample

namespace FirstRankExample

open TopologicalSpace Function

open DirectImage

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hsurj hc

variable {D : Opens RiemannSphere}
  {I : Type} [Fintype I]
  {s : I → HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) D}

-- The lower bound uses vanishing of the second Betti number.
example (hb : bettiNumber X 2 = 0) (hD : (D : Set RiemannSphere).Nonempty)
    (hs : HolomorphicModule.IsFreeTuple s) :
    0 < Fintype.card I :=
  card_pos_freeTuple_holomorphicFirstDirectImage_sphere hp hsurj hc hb hD hs

variable {β : holomorphicCohomology E X 1}
  (hβ : HolomorphicModule.IsFrame (holomorphicFirstDirectImage hp)
    (U := ⊤) (moduleCohomologyZero _ (holomorphicFirstEdge hp β)))

include hβ

-- This conclusion uses a given frame. The Betti numbers are unrestricted.
example : finrank ℂ (holomorphicCohomology E X 1) = 1 :=
  finrank_holomorphicCohomology_one_of_frame_edge_sphere hp hsurj hc hβ

-- The vanishing of the first Betti number gives uniqueness.
example (hb : bettiNumber X 1 = 0) (L : PicardGroup E X)
    (hL : PicardGroup.chernClass L = 0) :
    ∃! c : ℂ, PicardGroup.exponentialClass (c • β) = L :=
  (chernClass_eq_zero_iff_existsUnique_of_frame_edge_sphere hp hsurj hc hβ hb L).mp hL

end FirstRankExample

namespace RealPeriodExample

open Function

variable {E : Type*} {M : Type} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M] [PreconnectedSpace M] [T2Space M]
  [FiniteDimensional ℂ E]

variable (E M)

-- No Kähler metric is given.
example : bettiNumber M 1 ≤ (↑(2 * Module.finrank ℂ (holomorphicCohomology E M 1)) : ℕ∞) :=
  firstBetti_le_twice_irregularity E M

-- Equality in the dimension bound forces spanning by rational periods.
example (h : (↑(2 * Module.finrank ℂ (holomorphicCohomology E M 1)) : ℕ∞) ≤ bettiNumber M 1) :
    Submodule.span ℂ (Set.range (rationalToHolomorphic E M 1)) = ⊤ :=
  span_rationalToHolomorphic_eq_top E M h

end RealPeriodExample

namespace FiberLowerExample

open TopologicalSpace Function

open DirectImage

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hsurj hc

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] (e : E ≃ₗ[ℂ] F × ℂ)
  (b : RiemannSphere) (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))

variable {V : Opens RiemannSphere}
  {I : Type} [Fintype I] {s : I → HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) V}

include e hd in
-- The frame can be supported away from the chosen regular value.
example (hv : (V : Set RiemannSphere).Nonempty) (hs : HolomorphicModule.IsFreeTuple s) :
    bettiNumber ↥(p ⁻¹' {b}) 1 ≤ (↑(2 * Fintype.card I) : ℕ∞) :=
  firstBetti_le_twice_card_regularFiber_sphere hp hsurj hc e b hd hv hs

-- A cohomology class on the fiber can be lifted near the chosen point.
example (h : let A := regularFiberAtlas e hp b hd
      letI := A.chartedSpace
      (↑(2 * Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {b}) 1)) : ℕ∞) ≤ bettiNumber ↥(p ⁻¹' {b}) 1) :
    let A := regularFiberAtlas e hp b hd
    letI := A.chartedSpace
    ∃ (D : Opens RiemannSphere) (hD : b ∈ D),
      Surjective ((holomorphicFirstGerm hp A.contMDiff_val (b := b) (fun z ↦ z.property)).app hD) :=
  exists_holomorphicFirstGerm_regularFiber_sphere hp hsurj hc e b hd h

end FiberLowerExample

namespace DeterminantExample

open HolomorphicModule CategoryTheory

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf ℂ B)}
  {ι κ : Type*}

-- An empty exterior product gives the unit section in rank zero.
example (C : TupleCover N (Fin 0) ι) (v : Fin 0 → onOpen N ⊤) (x : B) :
    (C.wedgeSection v).val x = 1 := by
  exact Matrix.det_isEmpty

variable (C : TupleCover N (Fin 2) ι) (D : TupleCover N (Fin 2) κ)
  (v : Fin 2 → moduleCohomology N 0)

-- Repeated classes have zero exterior product.
example (he : v 0 = v 1) : C.wedgeClasses v = 0 :=
  C.wedgeClassesAlternating.map_eq_zero_of_eq v he (by decide)

-- The two presentations need not have the same number of charts.
example : (C.detLineIso D).sectionsEquivComplex (C.wedgeClasses v) = D.wedgeClasses v :=
  C.detLineIso_wedgeClasses D v

variable [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]

-- If the determinant has degree zero, one independent pair gives a basis everywhere.
example (hd : C.detLine.degree = 0) (x : B) (hx : (C.wedgeClasses v).val x ≠ 0) :
    Module.finrank ℂ (moduleCohomology N 0) = 2 := by
  have h := (C.wedgeClasses_ne_zero_iff v).mpr ⟨x, hx⟩
  have hf : IsFreeTuple (fun j ↦ moduleCohomologyZero N (v j)) :=
    C.isFreeTuple_of_degree_zero hd h
  exact hf.finrank_eq_card.trans (Fintype.card_fin 2)

end DeterminantExample

namespace SphereEdgeExample

open Function

open DirectImage

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] (e : E ≃ₗ[ℂ] F × ℂ)
  (b : RiemannSphere) (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))

variable {I : Type} [Fintype I] [DecidableEq I] {ι : Type*}
  (C : HolomorphicModule.TupleCover (holomorphicFirstDirectImage hp) I ι)
  (β : I → holomorphicCohomology E X 1)

variable (hβ : let A := regularFiberAtlas e hp b hd
    letI := A.chartedSpace
    LinearIndependent ℂ (fun j ↦ holomorphicCohomologyPullback A.contMDiff_val 1 (β j)))

include hβ hsurj hc

-- No condition is imposed on either Betti number of the source.
example (hdg : C.detLine.degree ≤ 0) :
    ∃ g : Module.Basis I ℂ (holomorphicCohomology E X 1), ∀ i, g i = β i :=
  exists_basis_of_degree_nonpos_of_edge_sphere hp hsurj hc e b hd C β hβ hdg

end SphereEdgeExample

namespace IntegralFrameExample

open Function TopologicalSpace ANNS.AlgebraicTopology

-- A pair of determinant one and a change of the second generator.
example : IsIntegerBasisPair ((2, 3) : ℤ × ℤ) ((1, 2) : ℤ × ℤ) :=
  isIntegerBasisPair_of_det_one (by decide)

example {G : Type*} [AddCommGroup G] {g d : G} (h : IsIntegerBasisPair g d) (n : ℤ) :
    IsIntegerBasisPair g (n • g - d) := by
  simpa only [sub_eq_add_neg] using h.neg_right.add_left_multiple n

-- The primitive part is intrinsic.
example {G : Type*} [AddCommGroup G] {g d x y : G} (h : IsIntegerBasisPair g d)
    (k : IsIntegerBasisPair x y) (he : (6 : ℕ) • g = (6 : ℕ) • x) : g = x :=
  (h.eq_of_positive_multiple k (by decide) he).2

-- The second period cannot be zero.
example (E : Type*) (M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    {g d : SingularCohomology M ℤ 1} (h : IsIntegerBasisPair g d) :
    singularToHolomorphic E M (Int.castRingHom ℂ).toAddMonoidHom 1 d ≠ 0 := by
  simpa only [Complex.ofReal_zero, zero_smul] using (h.ne_real_smul_singular E 0).symm

-- One fiber detects rank two on the entire connected open.
variable {E D F : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B] [T2Space B]
  (e : E ≃ₗ[ℂ] F × D) {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  (hpr : IsProperMap p)
  (hs : Surjective p) [SecondCountableTopology X]
  {U : Opens B} [SecondCountableTopology ↥U] [PreconnectedSpace ↥U]
  (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))

include e hs hd

example (a : U) (ha : bettiNumber ↥(p ⁻¹' {a.val}) 1 = 2)
    {z : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U} (hz : z ≠ 0) (b : U) :
    ∃ (n : ℕ) (_ : 0 < n) (s : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U),
      n • s = z ∧ ∃ d, IsIntegerBasisPair (integralFirstValue (⟨p, hp.continuous⟩ : C(X, B))
        hpr b.val b.property s) d := by
  obtain ⟨n, hn, s, hsz, hprim⟩ :=
    exists_primitive_integral_section_of_regular e hp hpr hs hd a ha hz
  exact ⟨n, hn, s, hsz, hprim b⟩

end IntegralFrameExample

namespace ConstantPeriodExample

open Filter Function TopologicalSpace

-- Adding an integral multiple of the first period does not change the exponential.
example {z : ℂ} (hz : 0 < z.im) (k : ℤ) : UpperDisc.q z = UpperDisc.q (k + z) :=
  (UpperDisc.q_eq_iff_of_im_pos hz (by simpa using hz)).2 ⟨k, rfl⟩

-- An upper half plane ratio selects exactly one second generator.
example {G : Type*} [AddCommGroup G] {a b : G} (h : IsIntegerBasisPair a b)
    (f : G →+ ℂ) (ha : f a = 1) (hb : 0 < (f b).im) :
    ∃! d, IsIntegerBasisPair a d ∧ f d = f b :=
  h.existsUnique_of_q_eq f ha hb hb rfl

-- Boundedness away from a finite set suffices. Values on the omitted set are arbitrary.
example {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] [CompactSpace B] [PreconnectedSpace B]
    {f : B → ℂ} {K : Set B} (hK : K.Finite)
    (hd : ∀ b ∈ Kᶜ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f b) (hb : ∀ b ∈ Kᶜ, ‖f b‖ ≤ 1)
    {a b : B} (ha : a ∉ K) (hb' : b ∉ K) : f a = f b :=
  eq_of_bounded_on_codiscrete_curve hK.isClosed.isOpen_compl hK.compl_mem_codiscrete hd hb ha hb'

-- The two global sections form an integral basis on any connected subopen.
open DirectImage

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [T2Space X] [ChartedSpace ℂ B]
  {p : C(X, B)} {hp : IsProperMap p} {U V : Opens B}


variable {P : IntegralPeriods p hp U} {s : integralFirstSections p U}
  (hP : P.IsNormalized s)

variable [LocallyCompactSpace X] [SecondCountableTopology X] [StronglyLocallyContractibleSpace X]
  (h : HasProductBasis p U)

variable [IsManifold 𝓘(ℂ) ∞ B] [CompactSpace B] [PreconnectedSpace B]
  (hu : (U : Set B) ∈ codiscrete B)

include hP h hu

example (a : U) (e : V ≤ U) [ConnectedSpace ↥V] :
    ∃ t : integralFirstSections p U,
      IsIntegerBasisPair (integralFirstRestrict p e s) (integralFirstRestrict p e t) := by
  obtain ⟨τ, hτ, t, ht, _⟩ := hP.exists_frame h hu a
  exact ⟨t, ht.basis_pair_restrict p hp h e⟩

end ConstantPeriodExample

namespace SpherePeriodExample

open Function

open DirectImage

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hsurj hc

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] (e : E ≃ₗ[ℂ] F × ℂ)
  (a : RiemannSphere) (hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (ha : bettiNumber ↥(p ⁻¹' {a}) 1 = 2)

include hd ha

-- No condition on the first Betti number of the total space is used.
example {ι : Type*} (H : HolomorphicModule.FrameCover (holomorphicFirstDirectImage hp) ι)
    (hb : bettiNumber X 2 = 0) :
    let U := regularValueOpen e hp hp.continuous.isProperMap
    ∃ s t : integralFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) U,
      IsIntegralFrame (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) hp.continuous.isProperMap s t := by
  obtain ⟨m, hm, β, γ, _, _, _, n, hn, τ, hτ, s, t, _, hst, _⟩ :=
    exists_constantPeriodFrame_sphere hp hsurj hc e a hd ha H hb a
  exact ⟨s, t, hst⟩

end SpherePeriodExample

namespace DiscFrameExample

open Function TopologicalSpace IsManifold

-- A projected nonzero multiple suffices, even when the meridian is not primitive.
example {X Y B : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    [AddCommGroup B] [Module ℚ B] {f : X →ₗ[ℚ] Y} {g : X →ₗ[ℚ] B} {u z : X}
    (hk : LinearMap.ker f = Submodule.span ℚ {u})
    (hw : ∃ w, f w = 0 ∧ g w ≠ 0) (hz : f z = 0) (hg : g z = 0) :
    z = 0 :=
  eq_zero_of_ker_eq_span hk (projection_ne_zero_of_ker_eq_span hk hw) hz hg

section Meridian

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)
  {U : Opens B} (e : ↥U ≃ₜ ℂ) (b : U)
  {W : Opens B} (hw : ∀ y, y ∈ W ↔ y ∈ U ∧ y ≠ b.val) (a : W)
  (hc : ∀ y ∈ U, IsPreconnected (p ⁻¹' {y}))
  (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b.val}))

include hpr hs e hw a hc hi in
-- A generator in the punctured tube is itself nonzero over the rationals.
example :
    let V := Opens.comap (ContinuousMap.subtypeVal (U : Set B)) W
    let q := tubeProjection hp.continuous U
    let hq := continuous_tubeProjection hp.continuous U
    ∃ u ∈ componentMeridians E (q ⁻¹' {b}) (fiberTube hq V) (q ⁻¹' {b}),
      IntegralHomology.toRational (fiberTube hq V) 1 u ≠ 0 := by
  obtain ⟨u, hu, _, hne⟩ := exists_tubeMeridian_ker_of_irreducible hp hpr hs e b hw a hc hi
  exact ⟨u, hu, fun h ↦ hne (by erw [h, map_zero])⟩

end Meridian

section Lifting

open DirectImage

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)
  {U : Opens B} (e : ↥U ≃ₜ ℂ) [SecondCountableTopology M]
  {V : Opens B} (hd : ∀ x, p x ∈ V → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  {s t : integralFirstSections (⟨p, hp.continuous⟩ : C(M, B)) V}
  (h : IsIntegralFrame (⟨p, hp.continuous⟩ : C(M, B)) hpr s t)

include hs e hd h

variable (b : U) (i : ∀ y ∈ U, y ≠ b.val → y ∈ V)
  (hc : ∀ y ∈ U, IsPreconnected (p ⁻¹' {y}))
  (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b.val}))

include i hc hi

-- Prescribe the second generator on all fibers of the regular part at once.
example :
    ∃! α : RationalCohomology (fiberTube hp.continuous U) 1,
      ∀ (a : U) (ha : a.val ∈ V),
        RationalCohomology.pullback (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a) 1 α =
          regularIntegralValue hp hpr hs hd ⟨a.val, ha⟩ t :=
  existsUnique_rationalClass_tube_of_integralFrame hp hpr hs e hd h b i hc hi t

-- The restriction at a regular center is included.
example (hb : b.val ∈ V) :
    Bijective (RationalCohomology.pullback
      (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) b) 1) :=
  bijective_rationalPullback_inclusionInTube_of_integralFrame hp hpr hs e hd h b i hc hi b hb

end Lifting

section Sphere

open DirectImage

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hsurj hc

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] (e : E ≃ₗ[ℂ] F × ℂ)
  (a : RiemannSphere) (hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (ha : bettiNumber ↥(p ⁻¹' {a}) 1 = 2)

include hd ha

-- Only the rank-one cover and the two Betti conditions are needed in addition to the map data.
example {ι : Type*} (H : HolomorphicModule.FrameCover (holomorphicFirstDirectImage hp) ι)
    (hb : bettiNumber X 2 = 0) (b : RiemannSphere)
    (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b})) :
    ∃ U : Opens RiemannSphere, b ∈ U ∧ Nonempty (↥U ≃ₜ ℂ) ∧
      ∀ c : U, (∀ x, p x = c.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
        Bijective (RationalCohomology.pullback
          (inclusionInTube (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) c) 1) := by
  obtain ⟨m, hm, β, γ, _, _, _, n, hn, τ, hτ, s, t, _, hst, _⟩ :=
    exists_constantPeriodFrame_sphere hp hsurj hc e a hd ha H hb a
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  obtain ⟨U, hU, _, he, _, h⟩ := exists_disc_bijective_rationalPullback_tube hp
    hp.continuous.isProperMap hsurj hc e hst b hi (Filter.univ_mem)
  exact ⟨U, hU, he, fun c hreg ↦ (h c hreg).1⟩

end Sphere

end DiscFrameExample

noncomputable section ArithmeticTransform

open LineCocycle PointBlowup
universe u

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  {ι κ : Type u} {L : LineCocycle E X ι} {K : LineCocycle E Y κ}
  {s : L.sections} {t : K.sections} {m : List ℕ} {p : Y → X}

variable [CompactSpace X] (d : finrank ℂ E = 2)
  (e : E ≃L[ℂ] ℂ × ℂ) (a : X) (ha : L.multiplicityAt s a ≠ ⊤)
  (hd : Dense {x | s.val x ≠ 0})

include hd in
example : 2 * arithmeticGenus (strictTransform e a s ha) =
    2 * arithmeticGenus s - (L.multiplicityAt s a).toNat *
      (((L.multiplicityAt s a).toNat : ℤ) - 1) :=
  arithmeticGenus_strictTransform e a s ha hd

include hd in
example (hc : HasSmoothCurveCover E {x | s.val x = 0}) :
    L.picardClass ∈ PicardGroup.riemannRochSubgroup d :=
  mem_riemannRochSubgroup_of_smooth_cover d hd hc

variable (h : IsStrictTransformSequence s t m p)

include h in
example : IsBlowdownSequence E m.length p := h.isBlowdownSequence

include h in
example : p '' {y | t.val y = 0} = {x | s.val x = 0} := h.image_zeroSet

include h hd in
example : 2 * arithmeticGenus s = 2 * arithmeticGenus t +
    (m.map fun (n : ℕ) ↦ (n : ℤ)*(n-1)).sum :=
  h.arithmeticGenus_eq hd

include h hd in
example (hc : HasSmoothCurveCover E {y | t.val y = 0}) :
    2 * arithmeticGenus s - 2 =
      (canonicalLine E X).intersectionNumber d L + L.intersectionNumber d L :=
  h.arithmeticGenus_adjunction d hd hc

include hd in
example (hr : HasSmoothStrictTransform s) :
    2 * (L.holomorphicEulerChar - structureEulerChar E X) =
      L.intersectionNumber d L - (canonicalLine E X).intersectionNumber d L :=
  L.surfaceRiemannRoch_of_mem d (hr.mem_riemannRochSubgroup d hd)

end ArithmeticTransform

noncomputable section DivisorResolution

open LineCocycle PointBlowup Module
universe u

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  {ι : Type u} {L : LineCocycle E X ι} {s : L.sections}
  (e : E ≃L[ℂ] ℂ × ℂ) (d : finrank ℂ E = 2)

include e in
example (s : L.sections) (n : ℕ) : IsClosed (singularLocusGE s n) :=
  isClosed_singularLocusGE e s n

include d in
example {K : Set X} (hK : IsCompact K) (hd : ∀ x ∈ K, L.multiplicityAt s x ≠ ⊤) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : T2Space Y)
      (κ : Type u) (A : LineCocycle E Y κ) (t : A.sections) (m : List ℕ) (p : Y → X),
      IsStrictTransformSequence s t m p ∧ (∀ k ∈ m, 2 ≤ k) ∧
      (∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ ∀ y, p y ∈ V → HasSmoothSupportAt t y) ∧
      ∀ y, p y ∉ {x ∈ K | ¬ HasSmoothSupportAt s x} →
        IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p y ∧
        (∀ z, p z = p y → z = y) ∧ (t.val y = 0 ↔ s.val (p y) = 0) :=
  exists_resolutionOn d hK hd

variable [CompactSpace X] (hs : Dense {x | s.val x ≠ 0})
  {κ ν : Type*} {B : LineCocycle E X κ} {t : B.sections}

include e hs in
example : {x | ¬ HasSmoothSupportAt s x}.Finite :=
  finite_nonsmoothSupport e hs

include d hs in
example : HasSmoothStrictTransform s :=
  hasSmoothStrictTransform d hs

include hs in
example : 2 * arithmeticGenus s - 2 =
    (canonicalLine E X).intersectionNumber d L + L.intersectionNumber d L :=
  arithmeticGenus_adjunction d hs

include hs in
example (A : LineCocycle E X ν) :
    moduleEulerChar (divisorModule s A) = A.intersectionNumber d L + 1 - arithmeticGenus s :=
  moduleEulerChar_divisorModule_eq_intersection d A hs

include hs in
example (ht : Dense {x | t.val x ≠ 0}) :
    arithmeticGenus (L.tensorSections B s t) =
      arithmeticGenus s + arithmeticGenus t + L.intersectionNumber d B - 1 :=
  arithmeticGenus_add d hs ht

include hs in
example (A : LineCocycle E X ν) (ht : Dense {x | t.val x ≠ 0})
    (he : A.picardClass = L.picardClass / B.picardClass) :
    2 * (A.holomorphicEulerChar - structureEulerChar E X) =
      A.intersectionNumber d A - (canonicalLine E X).intersectionNumber d A :=
  surfaceRiemannRoch_of_difference d A hs ht he

end DivisorResolution

noncomputable section ProperIntersection

open LineCocycle PointBlowup Module
universe u

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  {ι : Type u} {κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections} (d : finrank ℂ E = 2)
  (hs : Dense {x | s.val x ≠ 0}) (hf : (commonZeros s t).Finite)

include hs hf

example :
    L.intersectionNumber d K = ∑ᶠ x : X, (finrank ℂ (IntersectionAlgebra s t x) : ℤ) :=
  intersectionNumber_eq_sum_localIntersection d hs hf

example [ConnectedSpace X] :
    surfaceIntersectionForm X d
        (Singular.integralEvaluationEquiv X 2 L.firstChernLift)
        (Singular.integralEvaluationEquiv X 2 K.firstChernLift) =
      (intersectionCycle hf).degree :=
  (L.intersectionNumber_eq_chern d K).symm.trans (degree_intersectionCycle_eq d hs hf).symm

example : L.intersectionNumber d K = (commonZeros s t).ncard ↔
    ∀ x ∈ commonZeros s t, Function.Injective ((sectionDifferential s x).prod (sectionDifferential t x)) :=
  intersectionNumber_eq_ncard_iff d hs hf

example : L.intersectionNumber d K = 0 ↔ commonZeros s t = ∅ :=
  intersectionNumber_eq_zero_iff d hs hf

example (e : E ≃L[ℂ] ℂ × ℂ) (a : X) (ha : L.multiplicityAt s a ≠ ⊤)
    (hb : K.multiplicityAt t a ≠ ⊤) :
    localIntersection s t a = (L.multiplicityAt s a).toNat * (K.multiplicityAt t a).toNat ↔
      ∀ b : RiemannSphere, (strictTransform e a s ha).val (exceptional e a b) = 0 →
        (strictTransform e a t hb).val (exceptional e a b) ≠ 0 :=
  localIntersection_eq_mul_iff e a ha hb hs hf

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  {ν : Type u} {A : LineCocycle E Y ν} {v : A.sections} {m : List ℕ} {p : Y → X}
  (h : IsStrictTransformSequence s v m p)

example : (intersectionCycle (h.finite_commonZeros hf)).mapDomain p = intersectionCycle hf :=
  h.mapDomain_intersectionCycle hs hf

example (x : X) :
    (localIntersection s t x : ℤ) =
      ∑ᶠ y ∈ p ⁻¹' {x},
        (localIntersection v (K.pullbackSections h.isBlowdownSequence.holomorphic t) y : ℤ) :=
  h.localIntersection_eq_sum hs hf x

end ProperIntersection

noncomputable section NormalizedBranches

open LineCocycle Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] {ι κ : Type*}
  {L : LineCocycle E X ι} {K : LineCocycle E X κ} {s : L.sections} {t : K.sections}
  {Z : Set X} (d : finrank ℂ E = 2)

include d in
example (hd : Dense {x | s.val x ≠ 0}) (hf : {x | ¬ HasSmoothSupportAt s x}.Finite) :
    Nonempty (CurveResolution s) :=
  nonempty_curveResolution_of_finite d hd hf

example (hr : L.IsReducedSection s Z) (x : X) :
    L.multiplicityAt s x = 1 ↔ x ∈ hypersurfaceRegularLocus E Z :=
  hr.multiplicityAt_eq_one_iff_mem

variable (R : CurveResolution s)

example : IsCurveNormalization E {x | s.val x = 0} R.normalization :=
  R.isCurveNormalization

example : IsLocallyConstant R.weight :=
  R.isLocallyConstant_weight

example (hr : L.IsReducedSection s Z) : IsDefiningSection R.strict (range R.inclusion) :=
  R.isDefiningSection_strict hr

example (b : R.Curve) (h : IsolatedCommonZeroAt s t (R.normalization b)) :
    R.isCurveNormalization.branchOrder t b ≠ ⊤ :=
  R.isCurveNormalization.branchOrder_ne_top (s := s) rfl h

variable [CompactSpace X]

example (hf : (commonZeros s t).Finite) (x : X) :
    localIntersection s t x =
      ∑ b ∈ (R.isCurveNormalization.finite x).toFinset,
        R.weight b * (R.isCurveNormalization.branchOrder t b).toNat :=
  R.localIntersection_eq_sum hf x

example (hr : L.IsReducedSection s Z) (hf : (commonZeros s t).Finite) (x : X) :
    localIntersection s t x =
      ∑ b ∈ (R.isCurveNormalization.finite x).toFinset,
        (R.isCurveNormalization.branchOrder t b).toNat :=
  R.localIntersection_eq_sum_branchOrder hr hf x

end NormalizedBranches

noncomputable section NormalizationUniversal

open LineCocycle Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] {ι κ : Type*}
  {L : LineCocycle E X ι} {K : LineCocycle E X κ} {s : L.sections} {t : K.sections}
  {Z : Set X} (d : finrank ℂ E = 2)

include d in
example (hs : Dense {x | s.val x ≠ 0}) :
    IsDiscrete {x | ¬ HasSmoothSupportAt s x} :=
  isDiscrete_nonsmoothSupport d hs

variable {A B : Type} [TopologicalSpace A] [ChartedSpace ℂ A] [IsManifold 𝓘(ℂ) ∞ A]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {i : B → X} {j : A → X} (h : IsCurveNormalization E Z i)

include d h in
example [PreconnectedSpace A] (hz : IsAnalyticHypersurface E Z)
    (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hs : ∀ a, j a ∈ Z) (hn : ∃ a b, j a ≠ j b) :
    ∃! g : A → B, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g ∧ i ∘ g = j :=
  h.existsUnique_lift_of_nonconstant hj hz d hs hn

include d h in
example [T2Space A] (hz : IsAnalyticHypersurface E Z) (k : IsCurveNormalization E Z j) :
    ∃! e : A ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ B, i ∘ e = j :=
  h.existsUnique_equiv_of_analytic k hz d

example (k : IsCurveNormalization E Z j) (e : A ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ B)
    (he : i ∘ e = j) (a : A) :
    h.branchOrder t (e a) = k.branchOrder t a :=
  h.branchOrder_equiv k he t a

include d in
example [CompactSpace X] (hr : L.IsReducedSection s Z)
    (hf : (commonZeros s t).Finite) (x : X) :
    localIntersection s t x =
      ∑ b ∈ (h.finite x).toFinset, (h.branchOrder t b).toNat :=
  h.localIntersection_eq_sum_branchOrder d hr hf x

end NormalizationUniversal

noncomputable section NormalizationGenus

open LineCocycle RiemannSphere
open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] {ι κ : Type*}
  {L : LineCocycle E X ι} (K : LineCocycle E X κ) {s : L.sections}
  {Z : Set X} (d : finrank ℂ E = 2)
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {i : B → X} (h : IsCurveNormalization E Z i)

include h in
example (hr : L.IsReducedSection s (range i)) :
    (hr.pullbackSequence h.holomorphic K).ShortExact :=
  hr.shortExact_pullbackSequence h.holomorphic K h.proper.isClosedMap h.finite

include h d

example (ha : IsAnalyticHypersurface E Z) (x : X) :
    FiniteDimensional ℂ (h.defect x) ∧
      (0 < h.delta x ↔ x ∈ Z \ hypersurfaceRegularLocus E Z) :=
  ⟨h.finiteDimensional_defect d ha x,h.delta_pos_iff d ha x⟩

example (ha : IsAnalyticHypersurface E Z) :
    ConnectedSpace B ↔ IsIrreducibleAnalyticSubset E Z :=
  h.connectedSpace_iff_irreducible d ha

variable [CompactSpace X] (hr : L.IsReducedSection s Z)

include hr

example : arithmeticGenus s = 1 - structureEulerChar ℂ B + h.totalDelta :=
  h.arithmeticGenus_eq d hr

example [ConnectedSpace B] : arithmeticGenus s = (curveGenus B : ℤ) + h.totalDelta ∧
    (arithmeticGenus s = (curveGenus B : ℤ) ↔ IsSmoothHypersurface ℂ E Z) :=
  ⟨h.arithmeticGenus_eq_curveGenus_add_delta d hr,h.arithmeticGenus_eq_curveGenus_iff d hr⟩

example [ConnectedSpace B] [CompactSpace B] :
    intersectionNumber d K L = (K.pullback h.holomorphic).degree :=
  h.intersectionNumber_eq_degree d hr K

example [ConnectedSpace B] :
    2 * (curveGenus B : ℤ) - 2 =
      intersectionNumber d (canonicalLine E X) L + intersectionNumber d L L -
        2 * h.totalDelta :=
  h.adjunction_genus d hr

omit h d in
example (R : CurveResolution s) :
    2 * R.isCurveNormalization.totalDelta =
      (R.multiplicities.map fun (m : ℕ) ↦ (m : ℤ) * (m - 1)).sum :=
  R.twice_totalDelta_eq hr

omit h in
example (hc : IsIrreducibleAnalyticSubset E Z) :
    0 ≤ arithmeticGenus s ∧ (arithmeticGenus s = 0 ↔
      ∃ j : RiemannSphere → X, IsEmbeddedRationalCurve E j ∧ range j = Z) :=
  ⟨hr.arithmeticGenus_nonneg_of_irreducible d hc,hr.arithmeticGenus_eq_zero_iff_rational d hc⟩

end NormalizationGenus

noncomputable section LocalNormalization

open Filter Function TopologicalSpace LineCocycle holomorphicGerms
open scoped Topology

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] {x : X} {S : Set X} {f g : X → ℂ}
  (d : finrank ℂ E = 2)

include d in
example (hr : IsReducedEquationAt E S f x) :
    ∃ (U : Opens X) (hx : x ∈ U) (_ : T2Space U)
      (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B)
      (_ : IsManifold 𝓘(ℂ) ∞ B) (_ : T2Space B) (i : B → U)
      (h : IsCurveNormalization E ((Subtype.val : U → X) ⁻¹' S) i),
      ∀ {g : X → ℂ} (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x),
        (∀ᶠ y in 𝓝 x, f y = 0 → g y = 0 → y = x) →
        FiniteDimensional ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hr.regular,ofFun hg}) ∧
        finrank ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hr.regular,ofFun hg}) =
          ∑ a ∈ (h.finite ⟨x,hx⟩).toFinset, (curveOrderAt (g ∘ Subtype.val ∘ i) a).toNat :=
  hr.exists_normalization_length d

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] {i : B → X} (h : IsCurveNormalization E S i)
  {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections}

include h

example (hs : {y | s.val y = 0} = S) :
    IsolatedCommonZeroAt s t x ↔ ∀ a, i a = x → h.branchOrder t a ≠ ⊤ :=
  h.isolatedCommonZeroAt_iff hs

example (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x) :
    (∀ᶠ y in 𝓝 x, y ∈ S → g y = 0 → y = x) ↔
      ∀ a : ↥(i ⁻¹' {x}), fiberPullback h.holomorphic x (ofFun hg) a ≠ 0 :=
  h.isolated_iff_fiberPullback_ne_zero hg

variable [T2Space X]

include d

example (ha : IsAnalyticHypersurface E S) (hr : IsReducedEquationAt E S f x)
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x)
    (ho : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0 → y = x) :
    finrank ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hr.regular,ofFun hg}) =
      ∑ a ∈ (h.finite x).toFinset, (curveOrderAt (g ∘ i) a).toNat :=
  (h.length_eq_sum_curveOrder d ha hr hg ho).2

example (hr : L.IsReducedSection s S) (ho : IsolatedCommonZeroAt s t x) :
    localIntersection s t x =
      ∑ a ∈ (h.finite x).toFinset, (h.branchOrder t a).toNat :=
  h.localIntersection_eq_sum_branchOrder_of_isolated d hr ho

omit h in
example (ha : IsAnalyticHypersurface E S)
    (hf : {y ∈ S | ¬ IsHolomorphicSliceAt ℂ ℂ E S y}.Finite) :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B)
      (_ : IsManifold 𝓘(ℂ) ∞ B) (_ : T2Space B) (i : B → X),
      IsCurveNormalization E S i :=
  ha.exists_normalization_of_finite d hf

end LocalNormalization

noncomputable section RationalTree

open Function LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] [T2Space X] {S T : Set X}
  (d : finrank ℂ E = 2) (h : IsAnalyticHypersurface E S)
  {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections}

include d in
example (hs : L.IsReducedSection s S) (ht : K.IsReducedSection t T) (hf : (S ∩ T).Finite) :
    (L.tensor K).IsReducedSection (L.tensorSections K s t) (S ∪ T) :=
  hs.tensor_of_finite d.ge ht hf

include h in
example : (curveIntersectionGraph E S).Connected ↔ IsConnected S :=
  h.connected_curveIntersectionGraph_iff

example [Fintype ↥(analyticComponents E S)] :
    2 * h.arithmeticGenus = 2 + (∑ C, (2 * h.componentGenus C - 2)) +
      ∑ C, ∑ D, h.componentWeight d C D := h.twice_arithmeticGenus d

example [Fintype ↥(analyticComponents E S)] (hc : IsConnected S) :
    (∑ C, h.componentGenus C) + (Nat.card (curveIntersectionGraph E S).edgeSet : ℤ) + 1 -
        (Nat.card ↥(analyticComponents E S) : ℤ) ≤ h.arithmeticGenus :=
  (h.genus_bound_and_tree d hc).1

include d in
example (hr : L.IsReducedSection s S) (hc : IsConnected S) : 0 ≤ arithmeticGenus s :=
  hr.arithmeticGenus_nonneg d hc

example (hr : L.IsReducedSection s S) (hc : IsConnected S) :
    arithmeticGenus s = 0 ↔ hr.isAnalyticHypersurface.IsRationalTree d :=
  hr.arithmeticGenus_eq_zero_iff_tree d hc

variable (ht : h.IsRationalTree d) (A B C : ↥(analyticComponents E S))

include ht

example (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C) : A.val ∩ B.val ∩ C.val = ∅ :=
  ht.no_triple d h A B C hab hac hbc

example (hne : A ≠ B) (hn : (A.val ∩ B.val).Nonempty) :
    ∃ x, A.val ∩ B.val = {x} ∧ Injective
      ((sectionDifferential (h.component A.property).reducedSection x).prod
       (sectionDifferential (h.component B.property).reducedSection x)) :=
  ht.transverse d h A B hne hn

end RationalTree

namespace RegularRankExample

open DirectImage TopologicalSpace Function

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hsurj hc

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] (e : E ≃ₗ[ℂ] F × ℂ)
  (b : RiemannSphere) (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))

-- The rank is bounded even away from the chosen regular value.
example {V : Opens RiemannSphere} (hv : (V : Set RiemannSphere).Nonempty)
    {I : Type} [Fintype I] {s : I → HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) V}
    (hs : HolomorphicModule.IsFreeTuple s) :
    let A := regularFiberAtlas e hp b hd
    letI := A.chartedSpace
    Fintype.card I ≤ Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {b}) 1) :=
  card_le_finrank_regularFiber_sphere hp hsurj hc e b hd hv hs

variable (hb : bettiNumber X 2 = 0)
  (hdim : let A := regularFiberAtlas e hp b hd
      letI := A.chartedSpace
      Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {b}) 1) ≤ 1)

include hb hdim

-- Only one regular value is needed.
example : finrank ℂ (holomorphicCohomology E X 1) = 1 :=
  finrank_holomorphicCohomology_one_of_fiber_sphere hp hsurj hc e b hd hb hdim

-- The same lift gives a global frame and describes the Chern kernel.
example (a : RiemannSphere) :
    ∃ β : holomorphicCohomology E X 1,
      HolomorphicModule.IsFrame (holomorphicFirstDirectImage hp)
        (U := ⊤) (moduleCohomologyZero _ (holomorphicFirstEdge hp β)) ∧
      ∀ L : PicardGroup E X, PicardGroup.chernClass L = 0 ↔
        ∃ c : ℂ, PicardGroup.exponentialClass (c • β) = L := by
  obtain ⟨_, _, β, _, _, _, _, hframe, _, _, hkernel⟩ :=
    exists_integralEdgeFrame_of_fiber_sphere hp hsurj hc e b hd hb hdim a
  exact ⟨β, hframe, hkernel⟩

end RegularRankExample

namespace PeriodRankExample

open TopologicalSpace Function

open DirectImage

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hsurj hc

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] (e : E ≃ₗ[ℂ] F × ℂ)
  (b : RiemannSphere) (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))

variable {V : Opens RiemannSphere}
  {I : Type} [Fintype I] {s : I → HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) V}

-- One fiber of irregularity two and first Betti number four suffices.
example (hv : (V : Set RiemannSphere).Nonempty) (hs : HolomorphicModule.IsFreeTuple s)
    (hfour : bettiNumber ↥(p ⁻¹' {b}) 1 = 4)
    (htwo : let A := regularFiberAtlas e hp b hd
      letI := A.chartedSpace
      Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {b}) 1) = 2) :
    Fintype.card I = 2 := by
  have hint : let A := regularFiberAtlas e hp b hd
      letI := A.chartedSpace
      (↑(2 * Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {b}) 1)) : ℕ∞) ≤ bettiNumber ↥(p ⁻¹' {b}) 1 := by
    dsimp only at htwo ⊢
    rw [htwo, hfour]
    norm_num
  exact (card_eq_finrank_regularFiber_sphere hp hsurj hc e b hd hint hv hs).trans htwo

-- The values of an actual frame give unique coordinates.
example (hb : b ∈ V) (hs : HolomorphicModule.IsFreeTuple s)
    (h : let A := regularFiberAtlas e hp b hd
      letI := A.chartedSpace
      (↑(2 * Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {b}) 1)) : ℕ∞) ≤ bettiNumber ↥(p ⁻¹' {b}) 1) :
    let A := regularFiberAtlas e hp b hd
    letI := A.chartedSpace
    ∀ t : holomorphicCohomology F ↥(p ⁻¹' {b}) 1, ∃! c : I → ℂ,
      (∑ i, c i • (holomorphicFirstGerm hp A.contMDiff_val (b := b) (fun z ↦ z.property)).app hb (s i)) = t :=
  existsUnique_fiberCoordinates_sphere hp hsurj hc e b hd hb hs h

end PeriodRankExample

noncomputable section DivisorDivision

open LineCocycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
  {ι κ : Type*} {L : LineCocycle E M ι} {s : L.sections} {K : LineCocycle E M κ}
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E M)} (F : DivisorFrames s A)
  {u : moduleCohomology A 0} {a : K.sections} {b : K.Hom L}
  (h : VanishesOn u a) (he : b.mapSections a = s) (hd : Dense {y | s.val y ≠ 0})

example : VanishesOn u s ↔ u = 0 := F.isDivisorLine.vanishesOn_iff

example : VanishesOn u a ↔ ∀ y, sectionGerm a y ∣
    (F.generator y y).coeff (cohomologyZeroGerm A y u) := vanishesOn_iff_dvd F he

example (hu : u ≠ 0) : ∃ y, b.val y = 0 :=
  h.exists_zero_residual F.isDivisorLine hu he

variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] {p : C → M}
  (hp : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ p) (hb : ∀ y, b.val (p y) = 0)

example : (h.residualHom F he hd hp hb).mapSections (K.pullbackSections hp a) =
    F.pullbackSections hp (fun y ↦ zero_of_residual he (hb y)) u :=
  h.residualHom_mapSections F he hd hp hb

variable [IsManifold 𝓘(ℂ) ∞ C] [T2Space C] [CompactSpace C] [ConnectedSpace C]

example (hn : h.residualHom F he hd hp hb ≠ 0) :
    K.degreeOnCurve hp ≤ F.degreeOnCurve hp (fun y ↦ zero_of_residual he (hb y)) :=
  h.degree_le_of_residualHom_ne_zero F he hd hp hb hn

example (ha : ∀ x, a.val x ≠ 0) (hn : h.residualHom F he hd hp hb ≠ 0)
    (hle : F.degreeOnCurve hp (fun y ↦ zero_of_residual he (hb y)) ≤ 0)
    (y : C) : IsDivisorGenerator s (cohomologyZeroGerm A (p y) u) :=
  h.generates_of_degree_nonpos F he hd hp hb ha hn hle y

end DivisorDivision

namespace IntegralTubeExample

open Function TopologicalSpace IsManifold

-- This tests simultaneous lifting for a pair with different denominators.
example : ∃ (n : ℕ) (_ : 0 < n) (m : Bool → ℤ),
    ∀ j : Bool, (m j : ℚ) = n • (if j then (3 / 2 : ℚ) else 5 / 3) := by
  refine exists_common_positive_multiple (Int.castRingHom ℚ).toAddMonoidHom
    (fun j : Bool ↦ if j then (3 / 2 : ℚ) else 5 / 3) ?_
  intro j
  cases j
  · exact ⟨3, by decide, 5, by norm_num⟩
  · exact ⟨2, by decide, 3, by norm_num⟩

-- No compactness or choice of a splitting of homology is necessary.
example {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {p : C(X, B)}
    (h : HasLocalProducts p) [PathConnectedSpace B] (a : B) [PathConnectedSpace ↥(p ⁻¹' {a})] :
    Exact (FirstHomology.map (ContinuousMap.subtypeVal (p ⁻¹' {a}))) (FirstHomology.map p) :=
  h.exact_firstHomology a

open DirectImage

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)
  {U : Opens B} (e : ↥U ≃ₜ ℂ) [SecondCountableTopology M]
  {V : Opens B} (hd : ∀ x, p x ∈ V → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  {s t : integralFirstSections (⟨p, hp.continuous⟩ : C(M, B)) V}
  (h : IsIntegralFrame (⟨p, hp.continuous⟩ : C(M, B)) hpr s t)

include hs e hd

variable (b : U) (i : ∀ y ∈ U, y ≠ b.val → y ∈ V)
  (hc : ∀ y ∈ U, IsPreconnected (p ⁻¹' {y}))
  (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b.val}))

include i hc

-- There is no condition on the number of components of the central divisor.
example : Module.Finite ℤ (FirstHomology (fiberTube hp.continuous U)) :=
  moduleFinite_firstHomology_disc hp hpr hs e b (fun x hx hne ↦ hd x (i _ hx hne)) hc

include h hi

variable [ParacompactSpace ↥(Opens.comap (⟨p, hp.continuous⟩ : C(M, B)) U)]

example (z : integralFirstSections (⟨p, hp.continuous⟩ : C(M, B)) V) :
    ∃ (n : ℕ) (_ : 0 < n) (x : integralTubeClasses (⟨p, hp.continuous⟩ : C(M, B)) U),
      integralFirstRestrict _ (inf_le_left : U ⊓ V ≤ U) (integralTubeEdge _ U x) =
        n • integralFirstRestrict _ (inf_le_right : U ⊓ V ≤ V) z := by
  obtain ⟨n, hn, x, hx⟩ := exists_integralTubeEdge_of_integralFrame hp hpr hs e hd h b i hc hi
    (fun _ : Unit ↦ z)
  exact ⟨n, hn, x (), hx ()⟩

example
    {g : HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) U}
    (hg : HolomorphicModule.IsFrame _ g) (τ : ℂ)
    (hτ : (show HolomorphicFunction ℂ V from ⟨fun _ ↦ τ, contMDiff_const⟩) •
      localIntegralToHolomorphic hp V s = localIntegralToHolomorphic hp V t) :
    ∃ (n : ℕ) (_ : 0 < n) (x y : integralTubeClasses (⟨p, hp.continuous⟩ : C(M, B)) U),
      integralFirstRestrict _ (inf_le_left : U ⊓ V ≤ U) (integralTubeEdge _ U x) =
        n • integralFirstRestrict _ (inf_le_right : U ⊓ V ≤ V) s ∧
      integralFirstRestrict _ (inf_le_left : U ⊓ V ≤ U) (integralTubeEdge _ U y) =
        n • integralFirstRestrict _ (inf_le_right : U ⊓ V ≤ V) t ∧
      (show HolomorphicFunction ℂ U from ⟨fun _ ↦ τ, contMDiff_const⟩) •
          localIntegralToHolomorphic hp U (integralTubeEdge _ U x) =
        localIntegralToHolomorphic hp U (integralTubeEdge _ U y) :=
  exists_integralPair_period_tube hp hpr hs e hd h b i hc hi hg τ hτ

end IntegralTubeExample

namespace PeriodClassExample

open Function TopologicalSpace IsManifold
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison

section Classes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

-- The difference is in the coefficient map, not in the source class.
example (f g : ℤ →+ ℂ) (z : Hs (GX (TopCat.of X) ℤ) 1)
    (h : constantHolomorphicClass E X f 1 z = constantHolomorphicClass E X g 1 z) :
    constantHolomorphicClass E X (f - g) 1 z = 0 := by
  rw [constantHolomorphicClass_sub, h, sub_self]

example (τ : ℂ) (z : Hs (GX (TopCat.of X) ℤ) 1) :
    constantHolomorphicClass E X (τ • (Int.castRingHom ℂ).toAddMonoidHom) 1 z =
      τ • integralHolomorphicClass E X 1 z :=
  constantHolomorphicClass_smul E X τ _ 1 z

end Classes

section Restriction

open DirectImage

variable {E : Type*} {X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  [T2Space X] {U V W : Opens B} {b : B}
  [ParacompactSpace ↥(Opens.comap (⟨p, hp.continuous⟩ : C(X, B)) U)]

-- No properness or connectedness assumption is used here.
example (hb : b ∈ U) (τ : ℂ)
    (x y : integralTubeClasses (⟨p, hp.continuous⟩ : C(X, B)) U)
    (he : (show HolomorphicFunction ℂ U from ⟨fun _ ↦ τ, contMDiff_const⟩) •
        localIntegralToHolomorphic hp U (integralTubeEdge _ U x) =
      localIntegralToHolomorphic hp U (integralTubeEdge _ U y)) :
    ∃ V : Opens B, V ≤ U ∧ b ∈ V ∧
      ∀ {W : Opens B} (i : W ≤ U), W ≤ V →
        τ • integralHolomorphicClass E ↥(Opens.comap (⟨p, hp.continuous⟩ : C(X, B)) W) 1
            (integralTubeRestrict _ i x) =
          integralHolomorphicClass E ↥(Opens.comap (⟨p, hp.continuous⟩ : C(X, B)) W) 1
            (integralTubeRestrict _ i y) :=
  exists_tube_period hp hb τ x y he

end Restriction

section Sphere

open DirectImage

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hsurj hc

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] (e : E ≃ₗ[ℂ] F × ℂ)
  (a : RiemannSphere) (hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (ha : bettiNumber ↥(p ⁻¹' {a}) 1 = 2)

variable {ι : Type*} (H : HolomorphicModule.FrameCover (holomorphicFirstDirectImage hp) ι)

include H hd ha in
example (hb : bettiNumber X 2 = 0) :
    let V := regularValueOpen e hp hp.continuous.isProperMap
    ∃ (τ : ℂ) (_ : 0 < τ.im) (s t : integralFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) V),
      IsIntegralFrame (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) hp.continuous.isProperMap s t ∧
      ∀ b, IsIrreducibleAnalyticSubset E (p ⁻¹' {b}) →
        ∀ O : Opens RiemannSphere, b ∈ O →
          ∃ W : Opens RiemannSphere, b ∈ W ∧ W ≤ O ∧ Nonempty (↥W ≃ₜ ℂ) ∧
            (∀ z, p z ∈ W → p z ≠ b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p z)) ∧
            ∃ (n : ℕ) (_ : 0 < n) (x y : integralTubeClasses (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) W),
              (∀ (a : W) (ha : a.val ∈ V),
                BaseMap.pullConstant (TopCat.ofHom (inclusionInTube (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) a)) ℤ 1 x =
                  n • integralFirstValue (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) hp.continuous.isProperMap a.val ha s ∧
                BaseMap.pullConstant (TopCat.ofHom (inclusionInTube (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) a)) ℤ 1 y =
                  n • integralFirstValue (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) hp.continuous.isProperMap a.val ha t) ∧
              τ • integralHolomorphicClass E (fiberTube hp.continuous W) 1 x =
                integralHolomorphicClass E (fiberTube hp.continuous W) 1 y :=
  exists_disc_period_classes_sphere hp hsurj hc e a hd ha H hb

end Sphere

end PeriodClassExample

namespace EllipticPeriodExample

open Function TopologicalSpace IsManifold
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison

variable {τ : ℂ} (hτ : 0 < τ.im)

include hτ in
example (a b : ℤ × ℤ) (h : periodEmbedding τ a = periodEmbedding τ b) :
    a = b :=
  injective_periodEmbedding hτ h

example (m n : ℤ) : (n : ℂ) - τ * m ∈ (normalizedPeriodPair hτ).lattice :=
  (mem_normalizedPeriodPair_lattice hτ).mpr ⟨(m, n), periodEmbedding_apply τ _⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X]

example (x y : Hs (GX (TopCat.of X) ℤ) 1)
    (h : τ • integralHolomorphicClass E X 1 x = integralHolomorphicClass E X 1 y) :
    constantHolomorphicClass E X (periodEmbedding τ) 1 (constantPairClass x y) = 0 := by
  rw [constantHolomorphicClass_periodEmbedding, h, sub_self]

-- The target classes are chosen before specifying the pair on the source.
example :
    let T := AddAction.orbitRel.Quotient (normalizedPeriodPair hτ).lattice ℂ
    ∃ a b : Hs (GX (TopCat.of T) ℤ) 1, ∀ x y : Hs (GX (TopCat.of X) ℤ) 1,
      τ • integralHolomorphicClass E X 1 x = integralHolomorphicClass E X 1 y →
        ∃ (f : X → T) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f),
          BaseMap.pullConstant (TopCat.ofHom ⟨f, hf.continuous⟩) ℤ 1 a = x ∧
          BaseMap.pullConstant (TopCat.ofHom ⟨f, hf.continuous⟩) ℤ 1 b = y :=
  exists_ellipticPeriodClasses hτ

end EllipticPeriodExample

namespace EllipticTubeExample

open Function TopologicalSpace IsManifold

example (τ : ℂ) (hτ : 0 < τ.im) :
    finrank ℚ (RationalCohomology
      (AddAction.orbitRel.Quotient (normalizedPeriodPair hτ).lattice ℂ) 1) = 2 :=
  finrank_rationalCohomology_ellipticCurve _

section Dense

variable {X B Y : Type} [TopologicalSpace X] [TopologicalSpace B]
  [TopologicalSpace Y] [T1Space Y] (p : C(X, B)) (hp : IsProperMap p)
  {U : Opens B} (f : C(↥(fiberTube p.continuous U), Y))

include hp in
example {S : Set ↥U} (hd : Dense S)
    (hs : ∀ a ∈ S, Surjective (f.comp (inclusionInTube p a))) (b : U) :
    Surjective (f.comp (inclusionInTube p b)) :=
  surjective_inclusionInTube_of_dense p hp f hd hs b

end Dense

section Curve

open DirectImage

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)
  [ConnectedSpace M] [SecondCountableTopology M] [Nontrivial B]
  (hc : ∀ y, (∀ x, p x = y → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {y}))
  (d : E ≃ₗ[ℂ] F × ℂ)
  {s t : integralFirstSections (⟨p, hp.continuous⟩ : C(M, B)) (regularValueOpen d hp hpr)}
  (h : IsIntegralFrame (⟨p, hp.continuous⟩ : C(M, B)) hpr s t)

include hs hc h

example (b : B)
    (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b}))
    {O : Opens B} (hb : b ∈ O) {g : HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) O}
    (hg : HolomorphicModule.IsFrame _ g) {τ : ℂ} (htau : 0 < τ.im)
    (hτ : (show HolomorphicFunction ℂ (regularValueOpen d hp hpr) from
        ⟨fun _ ↦ τ, contMDiff_const⟩) •
        localIntegralToHolomorphic hp _ s = localIntegralToHolomorphic hp _ t) :
    let V := regularValueOpen d hp hpr
    let T := AddAction.orbitRel.Quotient (normalizedPeriodPair htau).lattice ℂ
    ∃ W : Opens B, b ∈ W ∧ W ≤ O ∧ Nonempty (↥W ≃ₜ ℂ) ∧
      (∀ z, p z ∈ W → p z ≠ b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p z)) ∧
      ∃ f : C(↥(fiberTube hp.continuous W), T), ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f ∧
        Bijective (RationalCohomology.pullback f 1) ∧
        (∀ a : W, Surjective (f.comp (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a))) ∧
        ∀ a : W, a.val ∈ V → Bijective (RationalCohomology.pullback
          (f.comp (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a)) 1) :=
  exists_disc_ellipticMap_curve hp hpr hs hc d h b hi hb hg htau hτ

end Curve

section Sphere

open DirectImage

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hsurj hc

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] (e : E ≃ₗ[ℂ] F × ℂ)
  (a : RiemannSphere) (hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (ha : bettiNumber ↥(p ⁻¹' {a}) 1 = 2)

variable {ι : Type*} (H : HolomorphicModule.FrameCover (holomorphicFirstDirectImage hp) ι)

include H hd ha in
example (hb : bettiNumber X 2 = 0) (b : RiemannSphere)
    (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b})) (O : Opens RiemannSphere) (ho : b ∈ O) :
    ∃ (τ : ℂ) (hτ : 0 < τ.im) (W : Opens RiemannSphere) (hw : b ∈ W),
      W ≤ O ∧ ∃ f : C(↥(fiberTube hp.continuous W),
          AddAction.orbitRel.Quotient (normalizedPeriodPair hτ).lattice ℂ),
        ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f ∧ Bijective (RationalCohomology.pullback f 1) ∧
        Surjective (f.comp
          (inclusionInTube (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) (⟨b, hw⟩ : W))) := by
  obtain ⟨τ, hτ, hm⟩ := exists_disc_ellipticMap_sphere hp hsurj hc e a hd ha H hb
  obtain ⟨W, hw, hwo, _, _, f, hf, hbij, hsur, _⟩ := hm b hi O ho
  exact ⟨τ, hτ, W, hw, hwo, f, hf, hbij, hsur ⟨b, hw⟩⟩

end Sphere

end EllipticTubeExample

namespace RootCoverExample

open Function TopologicalSpace

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

section Presentation

variable {ι : Type} {L : LineCocycle E M ι}
  (T : HolomorphicFunction E M) (v : L.sections) {n : ℕ}
  (e : (LineCocycle.trivial E M).Iso (L.power n))
  (h : e.sectionsEquiv (LineCocycle.scalarSection T) = L.powSection v n)
  (hn : 0 < n)

example (x : M) :
    let D := RootPresentation.ofIso T v e h hn
    Nat.card {r : D.Cover // D.projection r = x} = n :=
  (RootPresentation.ofIso T v e h hn).card_projection x

variable [IsManifold 𝓘(ℂ, E) ∞ M] [FiniteDimensional ℂ E] [T2Space M]

example (hc : ∀ z : ℂ, z ≠ 0 → IsPreconnected (T ⁻¹' {z}))
    (ho : IsOpenMap T) (hp : IsProperMap (Set.rangeFactorization T)) (hz : ∃ x, T x = 0) :
    let D := RootPresentation.ofIso T v e h hn
    IsConnected (D.projection ⁻¹' (T ⁻¹' {0})) :=
  (RootPresentation.ofIso T v e h hn).isConnected_preimage_zero hc ho hp hz

end Presentation

variable [IsManifold 𝓘(ℂ, E) ∞ M] [FiniteDimensional ℂ E] [T2Space M]
  {f : M → ℂ}

example [PreconnectedSpace M] (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f)
    (hn : ∃ x, f x ≠ 0) (hi : IsIrreducibleAnalyticSubset E (f ⁻¹' {0})) :
    ∃ D : RootPresentation E f, ∀ r : D.Cover,
      IsReducedEquationAt E (D.parameter ⁻¹' {0}) D.parameter r := by
  obtain ⟨D, hd⟩ := exists_reduced_rootPresentation hf hn hi
  exact ⟨D, D.reduced_parameter hd⟩

example (D : RootPresentation E f) (hd : D.IsReduced) {c : ℂ → M}
    (hc : IsTransverseArc E (f ⁻¹' {0}) c) :
    curveOrderAt (f ∘ c) 0 = D.multiplicity :=
  D.order_transverse hd hc

example (D : RootPresentation E f) (z : ℂ) (hz : z ≠ 0) :
    Nonempty (↥(D.parameter ⁻¹' {z}) ≃ₜ ↥(f ⁻¹' {z ^ D.multiplicity})) := by
  obtain ⟨e, _⟩ := D.exists_fiberHomeomorph z hz
  exact ⟨e⟩

example {ι : Type} {L : LineCocycle E M ι} {n : ℕ} {s : (L.power n).sections}
    {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0} {S : Set M} (hS : IsCompact S)
    (v : S → L.Root s hn hs) (hv : Continuous v) (he : ∀ x, (v x).base = x.val) :
    ∃ U : Opens M, S ⊆ U ∧ (L.restrict U).IsTrivial := by
  obtain ⟨U, h, t, ht, _, _⟩ := LineCocycle.Root.exists_frame_root_of_compact hS v hv he
  exact ⟨U, h, t, ht⟩

end RootCoverExample

namespace RootComponentExample

open Function TopologicalSpace IsManifold

section General

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, F) ∞ N]

example {Z : Set M} {p : N → M} (h : IsAnalyticHypersurface E Z)
    (hi : IsIrreducibleAnalyticSubset E Z) (hp : IsLocalDiffeomorph 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ p)
    (hc : IsClosedMap p) {S : Set N} (hs : S ∈ analyticComponents F (p ⁻¹' Z))
    {Y : Type} {g : M → Y} (hg : SurjOn g Z univ) :
    SurjOn (g ∘ p) S univ := by
  rw [SurjOn, image_comp, h.image_component_preimage hi hp hc hs]
  exact hg

example {f : M → ℂ} (D : RootPresentation E f) {Y : Type} {g : M → Y}
    (hg : ∀ z, z ∈ range f → SurjOn g (f ⁻¹' {z}) univ) (r : D.Cover) :
    SurjOn (g ∘ D.projection) (D.parameter ⁻¹' {D.parameter r}) univ :=
  (D.surjOn_parameter_fiber_iff _).mpr (hg _ ⟨D.projection r, (D.parameter_pow r).symm⟩)

end General

section Tube

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (hc : ∀ b, IsConnected (p ⁻¹' {b}))

include hpr hc

example {U : Opens B} (b : U) (hU : IsConnected (U : Set B))
    (hu : (U : Set B) ⊆ (chartAt ℂ b.val).source)
    (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b.val})) :
    ∃ D : RootPresentation E (fun x : fiberTube hp.continuous U ↦ curveParameter b.val (p x.val)),
      ConnectedSpace D.Cover ∧ IsConnected (D.parameter ⁻¹' {0}) ∧
      ∀ r, IsReducedEquationAt E (D.parameter ⁻¹' {0}) D.parameter r := by
  obtain ⟨D, hd, hconn, hz, _⟩ := exists_rootPresentation_tube hp hpr hc b hU hu hi
  exact ⟨D, hconn, hz, D.reduced_parameter hd⟩

end Tube

section Sphere

open DirectImage

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hsurj hc

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] (e : E ≃ₗ[ℂ] F × ℂ)
  (a : RiemannSphere) (hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (ha : bettiNumber ↥(p ⁻¹' {a}) 1 = 2)

variable {ι : Type*} (H : HolomorphicModule.FrameCover (holomorphicFirstDirectImage hp) ι)

include H hd ha in
example (hb : bettiNumber X 2 = 0) (b : RiemannSphere)
    (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b})) (O : Opens RiemannSphere) (ho : b ∈ O) :
    ∃ (τ : ℂ) (hτ : 0 < τ.im) (W : Opens RiemannSphere), b ∈ W ∧ W ≤ O ∧
      ∃ (f : C(↥(fiberTube hp.continuous W),
          AddAction.orbitRel.Quotient (normalizedPeriodPair hτ).lattice ℂ))
        (D : RootPresentation E (fun x : fiberTube hp.continuous W ↦ curveParameter b (p x.val))),
        ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f ∧ Bijective (RationalCohomology.pullback f 1) ∧
        ∀ S ∈ analyticComponents E (D.parameter ⁻¹' {0}), SurjOn (f ∘ D.projection) S univ := by
  obtain ⟨τ, hτ, hm⟩ := exists_disc_ellipticRoot_sphere hp hsurj hc e a hd ha H hb
  obtain ⟨W, hw, hwo, _, _, _, f, D, _, _, _, _, hs, hf, hbij, _⟩ := hm b hi O ho
  exact ⟨τ, hτ, W, hw, hwo, f, D, hf, hbij, fun S hS ↦ (hs S hS).2⟩

end Sphere

end RootComponentExample

namespace BaseChangeExample

open Function TopologicalSpace IsManifold

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} (D : RootPresentation E f)

example (x : M) (hx : f x = 0) :
    Nat.card {r : D.Cover // (D.toBaseChange r).val = (x, 0)} =
      Nat.card {r : D.Cover // D.projection r = x} :=
  (D.card_toBaseChange_zero x hx).trans (D.card_projection x).symm

variable [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

example : IsProperMap D.toBaseChange ∧ Surjective D.toBaseChange :=
  ⟨D.isProperMap_toBaseChange, D.surjective_toBaseChange⟩

example (y : PowerBaseChange f D.multiplicity) (hy : y.val.2 ≠ 0) :
    ∃! r, D.toBaseChange r = y := by
  obtain ⟨r, hr⟩ := D.surjective_toBaseChange y
  refine ⟨r, hr, fun q hq ↦ D.injOn_toBaseChange ?_ ?_ (hq.trans hr.symm)⟩
  · exact (congrArg (fun t ↦ t.val.2) hq).trans_ne hy
  · exact (congrArg (fun t ↦ t.val.2) hr).trans_ne hy

example {g z : ℂ → ℂ} (hz : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ z)
    (L : RootPresentation ℂ g) (he : ∀ w, z w ^ L.multiplicity = g w) (hd : Dense {w | z w ≠ 0}) :
    ∃! v : ℂ → L.Cover, ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ) ∞ v ∧
      L.projection ∘ v = id ∧ L.parameter ∘ v = z :=
  L.existsUnique_lift contMDiff_id hz he hd

example [FiniteDimensional ℂ E] (hd : Dense {r | D.parameter r ≠ 0})
    {v : D.Cover → D.Cover} (hv : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ v)
    (hp : D.projection ∘ v = D.projection) (hz : D.parameter ∘ v = D.parameter) :
    v = id := by
  have h := D.existsUnique_lift D.isLocalDiffeomorph_projection.contMDiff
    D.contMDiff_parameter D.parameter_pow hd
  exact h.unique ⟨hv, hp, hz⟩ ⟨contMDiff_id, rfl, rfl⟩

example [FiniteDimensional ℂ E] (h : D.IsReduced) (y : PowerBaseChange f D.multiplicity) :
    D.NormalizesAt y.val.1 y.val.2 :=
  (D.isNormalization_of_reduced h).2.2.2 y

end BaseChangeExample

section NormalizedTube

open Function TopologicalSpace IsManifold

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (hc : ∀ b, IsConnected (p ⁻¹' {b}))

include hpr hc

example {U : Opens B} (b : U) (hU : IsConnected (U : Set B))
    (hu : (U : Set B) ⊆ (chartAt ℂ b.val).source)
    (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b.val})) :
    ∃ D : RootPresentation E (fun x : fiberTube hp.continuous U ↦ curveParameter b.val (p x.val)),
      D.IsNormalization ∧ ConnectedSpace D.Cover ∧ IsConnected (D.parameter ⁻¹' {0}) ∧
      (∀ r, IsReducedEquationAt E (D.parameter ⁻¹' {0}) D.parameter r) ∧
      (∀ x, Nat.card {r : D.Cover // D.projection r = x} = D.multiplicity) ∧
      IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ D.projection := by
  obtain ⟨D, hd, hconn, hz, _⟩ := exists_rootPresentation_tube hp hpr hc b hU hu hi
  exact ⟨D, D.isNormalization_of_reduced hd, hconn, hz, D.reduced_parameter hd,
    D.card_projection, D.isLocalDiffeomorph_projection⟩

end NormalizedTube

noncomputable section NumericalConnectedness

open LineCocycle CategoryTheory

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] [T2Space X] {ι κ : Type*}
  {L : LineCocycle E X ι} {s : L.sections} {K : LineCocycle E X κ}
  (D : IsCompactDivisor s) (d : finrank ℂ E = 2)
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  (H : IsDivisorLine s A) (u : moduleCohomology A 0)

example : ∃ (μ : Type) (J : LineCocycle E X μ) (a : J.sections) (b : J.Hom L),
    IsMaximalVanishing s u a b := exists_isMaximalVanishing D.dense D.compact u

example (C : ↥(divisorComponents s)) : 0 < D.weight C := D.weight_pos C

example [CompactSpace X] : D.degree d K = K.intersectionNumber d L :=
  D.degree_eq_intersectionNumber d K

example : D.lineDegree d (isDivisorLine_divisorModule K s) = D.degree d K :=
  D.lineDegree_divisorModule d K

variable (hz : ∀ j, D.multidegree d H j = 0) (hn : D.IsNumericallyConnected d)

example {a : K.sections} {b : K.Hom L} (h : IsMaximalVanishing s u a b) :
    (D.residual h.factor).degree d K ≤ 0 :=
  D.residual_intersection_nonpos d H h fun j ↦ (hz j).le

example (hu : u ≠ 0) (x : X) : IsDivisorGenerator s (cohomologyZeroGerm A x u) :=
  hn.generates D d H (fun j ↦ (hz j).le) hu x

example : finrank ℂ (moduleCohomology A 0) ≤ 1 :=
  hn.finrank_le_one D d H fun j ↦ (hz j).le

example : finrank ℂ (moduleCohomology A 0) = 1 ↔ Nonempty (divisorStructureModule s ≅ A) :=
  hn.finrank_eq_one_iff D d H fun j ↦ (hz j).le

example : finrank ℂ (moduleCohomology (divisorStructureModule s) 0) = 1 :=
  hn.finrank_structure D d

example (v : moduleCohomology (divisorStructureModule s) 0) :
    ∃! c : ℂ, c • divisorOne s = v := hn.existsUnique_constant D d v

end NumericalConnectedness

noncomputable section IntersectionOne

open LineCocycle
open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] {ι κ : Type*}
  {L : LineCocycle E X ι} {s : L.sections} {K : LineCocycle E X κ}
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s)) (d : finrank ℂ E = 2)
  (hn : D.IsNumericallyConnected d) {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  (H : IsDivisorLine s A) (hw : D.weight C = 1)
  (hnp : ∀ j, j ≠ C → D.multidegree d H j ≤ 0) (hc : D.multidegree d H C = 1)

example : Function.Injective (D.componentRestriction C d H) :=
  hn.injective_componentRestriction D C d H hw hnp

example (h : 1 < finrank ℂ (moduleCohomology A 0)) :
    ∃ i : RiemannSphere → X, IsEmbeddedRationalCurve E i ∧ range i = C.val :=
  hn.rational_component_of_one_lt_finrank D C d H hw hnp hc h

example (hm : ∀ j, 0 ≤ D.multidegree d H j) (ht : D.lineDegree d H = 1) :
    ∃! j, D.weight j = 1 ∧ D.multidegree d H j = 1 ∧
      ∀ k, k ≠ j → D.multidegree d H k = 0 :=
  D.exists_unique_degree_one_component d H hm ht

variable {a : K.sections} (ha : ∀ U : ↥(divisorComponents s), ∃ x ∈ U.val, a.val x ≠ 0)
  (hd : D.degree d K = 1)

example : ∃! U : ↥(divisorComponents s), ∃ x ∈ U.val, a.val x = 0 :=
  D.exists_unique_meeting_component d ha hd

example (hx : ∃ x ∈ C.val, a.val x = 0) : D.weight C = 1 :=
  (D.weight_one_of_meets C d ha hd hx).1

example (hx : ∃ x ∈ C.val, a.val x = 0) :
    finrank ℂ (moduleCohomology (divisorModule s K) 0) = 1 ∨
      (finrank ℂ (moduleCohomology (divisorModule s K) 0) = 2 ∧
        ∃ i : RiemannSphere → X, IsEmbeddedRationalCurve E i ∧ range i = C.val) :=
  hn.finrank_of_degree_one D C d ha hd hx

example {S : Set X} (hr : K.IsReducedSection a S) (hi : IsIrreducibleAnalyticSubset E S)
    (h : ¬ S ⊆ {x | s.val x = 0}) (hx : (C.val ∩ S).Nonempty)
    (hc : ¬ ∃ i : RiemannSphere → X, IsEmbeddedRationalCurve E i ∧ range i = C.val) :
    finrank ℂ (moduleCohomology (divisorModule s K) 0) = 1 :=
  hn.finrank_eq_one_of_intersection_one D C d hd hr hi h hx hc

end IntersectionOne

noncomputable section CompactIntersection

open LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] {ι κ ν : Type*}
  {L : LineCocycle E X ι} {s : L.sections} {K : LineCocycle E X κ}
  {a : K.sections} (D : IsCompactDivisor s) (d : finrank ℂ E = 2)

example : (commonZeros s a).Finite ↔
    ∀ U : ↥(divisorComponents s), ∃ x ∈ U.val, a.val x ≠ 0 :=
  D.finite_commonZeros_iff d

example (hf : (commonZeros s a).Finite) :
    D.degree d K = ∑ᶠ x : X, (localIntersection s a x : ℤ) :=
  D.degree_eq_sum_localIntersection d hf

example (hf : (commonZeros s a).Finite) :
    D.degree d K = (commonZeros s a).ncard ↔ ∀ x ∈ commonZeros s a,
      Function.Injective ((sectionDifferential s x).prod (sectionDifferential a x)) :=
  D.degree_eq_ncard_iff d hf

example (B : IsCompactDivisor a) : D.degree d K = B.degree d L :=
  D.degree_comm d B

example {b : K.Hom L} (he : b.mapSections a = s) (N : LineCocycle E X ν) :
    D.degree d N = (D.first he).degree d N + (D.residual he).degree d N :=
  D.degree_decomposition d he N

example {S : Set X} (hr : L.IsReducedSection s S) (hc : IsConnected S) :
    D.IsNumericallyConnected d :=
  D.isNumericallyConnected_of_reduced d hr hc

end CompactIntersection

noncomputable section CompactPresentation

open LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] {ι κ : Type*}
  {L : LineCocycle E X ι} {s : L.sections} {K : LineCocycle E X κ}
  {a : K.sections} (D : IsCompactDivisor s)

example : HasTransverseArcs D.equations.line D.equations.sectionAt :=
  D.hasTransverseArcs

example [Fintype ↥(divisorComponents s)] : Presents D.equations.line D.equations.sectionAt
    D.weight s := D.presents

example [Fintype ↥(divisorComponents s)] (h : {x | a.val x = 0} ⊆ {x | s.val x = 0}) :
    Presents D.equations.line D.equations.sectionAt (fun j ↦ D.weightOn j a) a :=
  D.presents_of_subset h

variable [T2Space X] (d : finrank ℂ E = 2)

example [Fintype ↥(divisorComponents s)] (n : ℤ) :
    D.IsMConnected d n ↔ (∃ x, s.val x = 0) ∧
      ∀ u v : ↥(divisorComponents s) → ℕ, u + v = D.weight → u ≠ 0 → v ≠ 0 →
        n ≤ (D.weightedDivisor v).degree d (weightedTensor D.equations.line u) :=
  D.isMConnected_iff_weighted d n

example (h : D.IsNumericallyConnected d) : IsConnected {x | s.val x = 0} :=
  h.isConnected D d

example {S : Set X} (hr : L.IsReducedSection s S) :
    D.IsNumericallyConnected d ↔ IsConnected S :=
  D.isNumericallyConnected_iff_of_reduced d hr

end CompactPresentation

noncomputable section ZariskiLemma

open LineCocycle Matrix

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T1Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections} (A : LineCocycle ℂ B κ)

example [PreconnectedSpace X] (hpr : IsProperMap p) (h : ∃ x, p x ≠ b) :
    IsCompactDivisor (fiberDivisorSection hp b) :=
  compact_fiberDivisorSection hp b hpr h

variable [T2Space X] (d : finrank ℂ E = 2)
  (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))]
  (hc : IsConnected (p ⁻¹' {b}))
  (x : ↥(divisorComponents (fiberDivisorSection hp b)) → ℤ)

example : D.degree d (A.pullback hp) = 0 := D.degree_fiber_zero hp b d A

example : x ⬝ᵥ D.componentMatrix d *ᵥ x ≤ 0 := D.fiber_nonpos hp b d x

example : D.componentMatrix d *ᵥ x = 0 ↔ ∃ k : ℤ, ∀ i, x i = k * (D.primitiveWeight i : ℤ) :=
  D.fiber_kernel hp b d hc x

example : x ⬝ᵥ D.componentMatrix d *ᵥ x = 0 ↔ ∃ k : ℤ, ∀ i, x i = k * (D.primitiveWeight i : ℤ) :=
  D.fiber_eq_zero_iff hp b d hc x

example : D.primitiveDivisor.IsNumericallyConnected d :=
  D.fiber_primitive_numericallyConnected hp b d hc

example : D.IsNumericallyConnected d ↔ D.multiplicity = 1 :=
  D.fiber_isNumericallyConnected_iff hp b d hc

example (v : moduleCohomology (divisorStructureModule D.primitiveSection) 0) :
    ∃! c : ℂ, c • divisorOne D.primitiveSection = v :=
  D.existsUnique_constant_primitive_fiber hp b d hc v

example (h : ∀ x, s.val x = 0 → p x = b) (hk : ∀ i, (D.componentDivisor i).degree d L = 0) :
    ∃ (n : ℕ) (e : L.Iso (D.primitiveLine.power n)),
      e.sectionsEquiv s = D.primitiveLine.powSection D.primitiveSection n :=
  D.exists_iso_primitive_pow_of_fiber hp b d hc h hk

end ZariskiLemma

noncomputable section VerticalCanonical

open Module LineCocycle Matrix

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections} (A : LineCocycle ℂ B κ)
  [T2Space X] [CompactSpace X] (d : finrank ℂ E = 2)

open scoped RiemannSphere

variable [PreconnectedSpace X] [Nontrivial B]
  (D : IsCompactDivisor (fiberDivisorSection hp b))
  (c : B) (H : IsCompactDivisor (fiberDivisorSection hp c))
  (hm : IsRelativelyMinimal E p) (hc : IsConnected (p ⁻¹' {b}))
  (hk : D.degree d (canonicalLine E X) = 0)

example (K : LineCocycle E X ι) : D.degree d K = H.degree d K :=
  D.degree_fiber_eq hp b d c H K

example : arithmeticGenus (fiberDivisorSection hp b) =
    arithmeticGenus (fiberDivisorSection hp c) :=
  D.fiber_arithmeticGenus_eq hp b d c H

example (hm' : IsMinimalSurface E X) : IsRelativelyMinimal E p :=
  hm'.isRelativelyMinimal p

example : ∀ i, (D.componentDivisor i).degree d (canonicalLine E X) = 0 :=
  D.fiber_component_canonical_zero hp b d hc hm hk

variable [Fintype ↥(divisorComponents (fiberDivisorSection hp b))]

example [Nontrivial ↥(divisorComponents (fiberDivisorSection hp b))]
    (i : ↥(divisorComponents (fiberDivisorSection hp b))) :
    D.componentMatrix d i i = -2 ∧ (D.component i).arithmeticGenus = 0 ∧
      ∃ j : RiemannSphere → X, IsEmbeddedRationalCurve E j ∧ range j = i.val :=
  D.fiber_component_of_reducible hp b d hc hm hk i

variable {u : (A.pullback hp).Hom (canonicalLine E X)}

example (h : ∀ x, p x = c → u.val x ≠ 0) : arithmeticGenus D.primitiveSection = 1 :=
  D.primitive_genus_one_of_evaluation_at hp b A d hc c H h

example (hs : Function.Surjective p) {S : Set B} (hS : S.Finite)
    (h : ∀ x, p x ∉ S → u.val x ≠ 0) :
    ∃ (n : ℕ) (f : (D.primitiveLine.power n).Hom
        ((A.pullback hp).homLine (canonicalLine E X))),
      f.mapSections (D.primitiveLine.powSection D.primitiveSection n) = u ∧
      ∀ x, f.val x = 0 → p x ∈ S \ {b} :=
  D.exists_vertical_canonical_factor hp b A d hs hm hS h hc

end VerticalCanonical

noncomputable section GeometricRatio

open Function TopologicalSpace CurveDivisor CategoryTheory
open Module LineCocycle Matrix

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  [T2Space X] [CompactSpace X] [PreconnectedSpace X] [Nontrivial B]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) {S : Set B} (hS : S.Finite)
  (hd : ∀ b ∉ S, ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : ∀ b ∉ S, IsConnected (p ⁻¹' {b}))

variable (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))]
  {U : Opens B} {t : HolomorphicFunction ℂ U}

example (hU : U ≤ CurveDivisor.domain (point b) b)
    (ht : ∀ z : U, t z = curveParameter b z.val) :
    ∃ j : (LineCocycle.trivial E (fiberTube hp.continuous U)).Iso
        ((D.primitiveLine.restrict (fiberTube hp.continuous U)).power D.multiplicity),
      j.sectionsEquiv (scalarSection (holomorphicPullback (contMDiff_tubeProjection hp U) t)) =
        (D.primitiveLine.restrict (fiberTube hp.continuous U)).powSection
          (D.primitiveLine.toOpen (fiberTube hp.continuous U) D.primitiveSection)
          D.multiplicity :=
  D.exists_primitiveParameterIso hp b hU ht

example (hb : b ∈ U) :
    HasTransverseArcs (fun j ↦ (D.equations.line j).restrict (fiberTube hp.continuous U))
      (fun j ↦ (D.equations.line j).toOpen (fiberTube hp.continuous U) (D.equations.sectionAt j)) :=
  D.tube_hasTransverseArcs hp b hb

example (hg : ∀ b, ∀ hb : b ∉ S, (regularFiberAtlas e hp b (hd b hb)).genus = 1) :
    ∀ b, ∀ hb : b ∉ S, (regularFiberAtlas e hp b (hd b hb)).order = 1 :=
  order_one_of_genus_one hp e hd hc hg

example : IsOpenMap p ∧ Surjective p ∧ ∀ b, IsConnected (p ⁻¹' {b}) :=
  isOpenMap_and_connected_fibers_off_finite hp hS hc

example (hg : ∀ b, ∀ hb : b ∉ S, (regularFiberAtlas e hp b (hd b hb)).genus = 1)
    (hm : IsRelativelyMinimal E p) :
    ∃ (A : LineCocycle ℂ B B) (φ : A.moduleSheaf ≅
        (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
      (Q : Function.locallyFinsupp B ℚ),
      (∀ b, HasProportionalFiberAt hp (evaluationHom hp φ.hom) b (Q b)) ∧
      (∀ x, p x ∉ S → (evaluationHom hp φ.hom).val x ≠ 0) ∧
      (∀ b ∉ S, Q b = 0) ∧
      (∀ (b : B) (D : IsCompactDivisor (fiberDivisorSection hp b))
        [Fintype ↥(divisorComponents (fiberDivisorSection hp b))],
        ∃ n : ℕ, n < D.multiplicity ∧ Q b = (n : ℚ) / D.multiplicity ∧
          ∃ f : (D.primitiveLine.power n).Hom ((A.pullback hp).homLine (canonicalLine E X)),
            f.mapSections (D.primitiveLine.powSection D.primitiveSection n) =
              evaluationHom hp φ.hom ∧
            ∀ x, f.val x = 0 → p x ∈ S \ {b}) ∧
      ∀ k : ℕ, Nonempty ((roundedLine A Q k).moduleSheaf ≅
        (holomorphicPushforward hp).obj ((canonicalLine E X).power k).moduleSheaf) ∧
        plurigenus E X k = finrank ℂ (roundedLine A Q k).sections :=
  LineCocycle.exists_elliptic_directImage_formula hp e hS hd hc hg hm

variable {κ : Type} (A : LineCocycle ℂ B κ)
  (hm : IsRelativelyMinimal E p) {u : (A.pullback hp).Hom (canonicalLine E X)}
  (h : ∀ x, p x ∉ S → u.val x ≠ 0)
  {q : ℚ} (hq : HasFiberRatioAt hp u b q) (h₁ : q < 1)

example (he : D.multiplicity = 1) : q = 0 := by
  obtain ⟨-,hs,hc'⟩ := isOpenMap_and_connected_fibers_off_finite hp hS hc
  have d : finrank ℂ E = 2 := e.finrank_eq.trans (by simp [finrank_prod])
  exact D.ratio_eq_zero_of_multiplicity_one hp b A d hs hm hS h (hc' b) hq h₁ he

example (d : finrank ℂ E = 2) (hn : D.IsNumericallyConnected d) : q = 0 := by
  obtain ⟨-,hs,hc'⟩ := isOpenMap_and_connected_fibers_off_finite hp hS hc
  exact D.ratio_eq_zero_of_numericallyConnected hp b A d hs hm hS h (hc' b) hq h₁ hn

end GeometricRatio

noncomputable section FiberNormalOrder

open CategoryTheory TopologicalSpace CurveDivisor
open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))
  (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))]

example {k : ℕ} {w : X → ℂ}
    (hw : (D.primitiveLine.power k).IsSectionAlong (p ⁻¹' {b}) w)
    (h : ∃ x ∈ p ⁻¹' {b}, w x ≠ 0) : D.multiplicity ∣ k :=
  D.multiplicity_dvd_of_isSectionAlong hp b hpr hc hw h

example {W : Opens X} (hw : p ⁻¹' {b} ⊆ W) :
    D.multiplicity ∣ orderOf (D.primitiveLine.restrict W).picardClass :=
  D.multiplicity_dvd_orderOf_restrict hp b hpr hc hw

example : orderOf D.primitiveLine.picardClass =
    D.multiplicity * orderOf ((line (point b)).pullback hp).picardClass :=
  D.orderOf_primitiveLine_eq_mul hp b hpr hc

example {U : Opens B} (hb : b ∈ U) (hU : U ≤ CurveDivisor.domain (point b) b) :
    orderOf (D.primitiveLine.restrict (fiberTube hp.continuous U)).picardClass =
      D.multiplicity :=
  D.orderOf_primitiveLine_tube hp b hpr hc hb hU

example (k : ℤ) : Nonempty (divisorStructureModule (fiberDivisorSection hp b) ≅
    divisorModule (fiberDivisorSection hp b) (D.primitiveLine.power k)) ↔
      (D.multiplicity : ℤ) ∣ k :=
  D.trivial_primitivePower_iff hp b hpr hc (fiberDivisorSection_zero_iff hp b) k

example (k : ℤ) : Nonempty (divisorStructureModule D.primitiveSection ≅
    divisorModule D.primitiveSection (D.primitiveLine.power k)) ↔
      (D.multiplicity : ℤ) ∣ k :=
  D.trivial_normalPower_iff hp b hpr hc k

example : Nonempty (divisorStructureModule D.primitiveSection ≅
    divisorModule D.primitiveSection D.primitiveLine) ↔ D.multiplicity = 1 :=
  D.trivial_normalLine_iff hp b hpr hc

example (d : finrank ℂ E = 2) (k : ℤ) :
    finrank ℂ (moduleCohomology
      (divisorModule D.primitiveSection (D.primitiveLine.power k)) 0) =
      if (D.multiplicity : ℤ) ∣ k then 1 else 0 :=
  D.finrank_normalPower hp b hpr hc d k

end FiberNormalOrder

noncomputable section FiberConstants

open CategoryTheory
open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))
  [PreconnectedSpace X] (d : Module.finrank ℂ E = 2)

example : Module.finrank ℂ (moduleCohomology
    (divisorStructureModule (fiberDivisorSection hp b)) 0) = 1 :=
  finrank_divisorStructure_fiber hp b hpr hc d

example (v : moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 0) :
    ∃! c : ℂ, c • divisorOne (fiberDivisorSection hp b) = v :=
  existsUnique_constant_fiber hp b hpr hc d v

example (h : ∀ᶠ z in Filter.codiscrete B, IsConnected (p ⁻¹' {z})) :
    Module.finrank ℂ (moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 0) = 1 :=
  finrank_divisorStructure_fiber_of_codiscrete hp b hpr d h

variable (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))]

example {j : ℤ} (hj : ¬ (D.multiplicity : ℤ) ∣ j) :
    Subsingleton (moduleCohomology (divisorModule D.primitiveSection
      (D.primitiveLine.power j)) 0) :=
  D.subsingleton_normalPower hp b hpr hc d hj

example (r : ℕ) (hr : 0 < r) (hm : r ≤ D.multiplicity) :
    finrank ℂ (moduleCohomology (divisorStructureModule
      (D.primitiveLine.powSection D.primitiveSection r)) 0) = 1 :=
  D.finrank_primitive_multiple hp b hpr hc d r hr hm

variable {ι κ μ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  (s : L.sections) (t : K.sections) (N : LineCocycle E X μ)

example (ht : Dense {x | t.val x ≠ 0}) : (divisorAdditionSequence s t N).ShortExact :=
  shortExact_divisorAdditionSequence s t N ht

example (r : ℕ) (hs : Dense {x | s.val x ≠ 0}) :
    (divisorThickeningSequence s N r).ShortExact :=
  shortExact_divisorThickeningSequence s N r hs

end FiberConstants

noncomputable section CompactDivisorCohomology

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set X} {i : B → X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B]
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections}
  (h : IsCurveNormalization E S i) (d : finrank ℂ E = 2)
  (hr : L.IsReducedSection s S) (K : LineCocycle E X κ)

example : moduleEulerChar (divisorModule s K) =
    (K.pullback h.holomorphic).holomorphicEulerChar - h.totalDelta :=
  h.moduleEulerChar_divisorModule_of_compact_source d hr K

example [ConnectedSpace B] : arithmeticGenus s = (curveGenus B : ℤ) + h.totalDelta :=
  h.arithmeticGenus_of_compact_source d hr

variable (D : IsCompactDivisor s)

example (q : ℕ) : FiniteDimensional ℂ (moduleCohomology (divisorModule s K) q) :=
  D.finiteDimensional_cohomology d K q

example (q : ℕ) (hq : 2 ≤ q) : Subsingleton (moduleCohomology (divisorModule s K) q) :=
  D.subsingleton_cohomology d K q hq

example : moduleEulerChar (divisorStructureModule s) = moduleIndex01 (divisorStructureModule s) :=
  D.moduleEulerChar_eq d (LineCocycle.trivial E X)

example {t : K.sections} {f : K.Hom L} (he : f.mapSections t = s) :
    (divisorFactorSequence K he).ShortExact :=
  shortExact_divisorFactorSequence K he D.dense

end CompactDivisorCohomology

namespace BiellipticMapExample

open Function

example (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L] :
    IsAlbaneseMap.{0} ℂ (id : EllipticQuotient L → _) :=
  isAlbaneseMap_torus_id L

example {B K : Submodule ℤ ℂ} [DiscreteTopology B] [DiscreteTopology K]
    [IsZLattice ℝ B] [IsZLattice ℝ K]
    {q : EllipticQuotient B →+ EllipticQuotient K}
    (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hn : q ≠ 0) :
    IsEllipticIsogeny q ∧ IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ q :=
  isEllipticIsogeny_of_ne_zero hq hn

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ Y]

example (h : IsBiellipticSurface E Y) :
    ∃ (B : Submodule ℤ ℂ) (_ : DiscreteTopology B) (_ : IsZLattice ℝ B)
      (p : Y → EllipticQuotient B), IsAlbaneseMap.{0} E p ∧ Surjective p ∧
      ∀ y, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p y) :=
  h.exists_albaneseMap

example
    (h : IsBiellipticSurface E Y) {K : Submodule ℤ ℂ} [DiscreteTopology K] [IsZLattice ℝ K]
    {f : Y → EllipticQuotient K} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f)
    (hn : ∃ x y, f x ≠ f y) :
    ∃ (B : Submodule ℤ ℂ) (_ : DiscreteTopology B) (_ : IsZLattice ℝ B)
      (p : Y → EllipticQuotient B) (q : EllipticQuotient B →+ EllipticQuotient K)
      (a : EllipticQuotient K),
      IsAlbaneseMap.{0} E p ∧ IsEllipticIsogeny q ∧ (∀ y, f y = q (p y) + a) ∧
      ∀ y, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) f y) := by
  obtain ⟨B, hB, hL, p, q, a, hp, _, _, hq, he, hd⟩ := h.exists_isogeny_factorization hf hn
  exact ⟨B, hB, hL, p, q, a, hp, hq, he, hd⟩

end BiellipticMapExample

namespace BiellipticReductionExample

open Function TopologicalSpace IsManifold

section

open Module

variable {E F : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {K : Submodule ℤ ℂ} [DiscreteTopology K]

variable {e : E ≃ₗ[ℂ] F × ℂ} {s : X → ℂ} {x : X → EllipticQuotient K}

example (h : IsBiellipticPairOffZero e s x) (r : X) (hr : s r ≠ 0) :
    Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) s r) :=
  h.regular r hr

example (h : IsBiellipticPairOffZero e s x) {z : ℂ} (hz : z ≠ 0) (he : z ∈ Set.range s) :
    ∃ hd : ∀ r, s r = z → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) s r),
      let A := regularFiberAtlas e h.parameter z hd
      letI := A.chartedSpace
      FactorsThroughEllipticAlbanese F (fun r : s ⁻¹' {z} ↦ x r.val) := by
  obtain ⟨hd, _, hf⟩ := h.fibers z hz he
  exact ⟨hd, hf⟩

end

section

open Module

variable {E F : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  (e : E ≃ₗ[ℂ] F × ℂ) {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)

example (a : B) (hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (hF : let A := regularFiberAtlas e hp a hd
          letI := A.chartedSpace
          IsBiellipticSurface F ↥(p ⁻¹' {a})) :
    IsConnected (p ⁻¹' {a}) ∧ bettiNumber ↥(p ⁻¹' {a}) 1 = 2 ∧
      ((canonicalLine E X).power 12).IsTrivialOnRegularFiber e hp a hd :=
  bielliptic_regularFiber e hp a hd hF

end

open DirectImage

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] (e : E ≃ₗ[ℂ] F × ℂ)
  (hF : ∀ a : RiemannSphere, ∀ hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
    let A := regularFiberAtlas e hp a hd
    letI := A.chartedSpace
    IsBiellipticSurface F ↥(p ⁻¹' {a}))

variable {ι : Type*} (H : HolomorphicModule.FrameCover (holomorphicFirstDirectImage hp) ι)

include hsurj hF H in
example (hb : bettiNumber X 2 = 0) (b : RiemannSphere)
    (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b})) (O : Opens RiemannSphere) (ho : b ∈ O) :
    ∃ (τ : ℂ) (hτ : 0 < τ.im) (W : Opens RiemannSphere), b ∈ W ∧ W ≤ O ∧
      ∃ (f : C(↥(fiberTube hp.continuous W),
          AddAction.orbitRel.Quotient (normalizedPeriodPair hτ).lattice ℂ))
        (D : RootPresentation E (fun x : fiberTube hp.continuous W ↦ curveParameter b (p x.val))),
        D.IsNormalization ∧ IsConnected (D.parameter ⁻¹' {0}) ∧
        12 ∈ trivialDegrees E D.Cover ∧
        IsBiellipticPairOffZero e D.parameter (f ∘ D.projection) ∧
        ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f ∧ Bijective (RationalCohomology.pullback f 1) ∧
        ∀ S ∈ analyticComponents E (D.parameter ⁻¹' {0}), SurjOn (f ∘ D.projection) S univ := by
  obtain ⟨τ, hτ, hm⟩ := exists_bielliptic_reduction_of_frameCover_sphere hp hsurj e hF H hb
  obtain ⟨W, hw, hwo, _, _, _, f, D, _, hn, _, hz, _, hs, _, ht, hpair, hf, hbij, _⟩ := hm b hi O ho
  exact ⟨τ, hτ, W, hw, hwo, f, D, hn, hz, ht, hpair, hf, hbij, fun S hS ↦ (hs S hS).2⟩

end BiellipticReductionExample

namespace BiellipticCohomologyExample

open Function

section

variable {E F : Type*} {N M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N]
  [TopologicalSpace M] [ChartedSpace E M] {p : N → M}
  (hp : IsLocalDiffeomorph 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ p) (hc : IsCoveringMap p)
  {d : ℕ} (hd : 0 < d) (hcard : ∀ y, Nat.card {x : N // p x = y} = d)

include hc hd hcard in
example (x : holomorphicCohomology E M 1)
    (hx : holomorphicCohomologyPullback hp.contMDiff 1 x = 0) :
    x = 0 := by
  apply injective_holomorphicFirstPullback_of_finite_cover hp hc hd hcard
  exact hx.trans (map_zero _).symm

end

section

attribute [local instance] productCharts isManifold_product

variable {E : Type*} {X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [ConnectedSpace B] [CompactSpace B] [Nontrivial B]

example (a : X)
    (x : holomorphicCohomology (E × ℂ) (X × B) 1)
    (hf : ∀ b : B, holomorphicCohomologyPullback (contMDiff_product_incl b) 1 x = 0)
    (hb : holomorphicCohomologyPullback (contMDiff_product_section a) 1 x = 0) :
    x = 0 :=
  eq_zero_of_holomorphicFirstPullback_slices a x hf hb

end

section

variable (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]

example (t : EllipticQuotient L) :
    holomorphicCohomologyPullback (isLocalDiffeomorph_torus_add L t).contMDiff 1 =
      LinearMap.id :=
  LinearMap.ext (holomorphicFirstPullback_elliptic_add L t)

end

variable {E : Type*} {Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]

example (h : IsBiellipticSurface E Y) :
    Module.finrank ℂ (holomorphicCohomology E Y 1) = 1 :=
  h.finrank_holomorphicCohomology_one

end BiellipticCohomologyExample

noncomputable section CompactRiemannRoch

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))
  (d : finrank ℂ E = 2)
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections}
  (A : LineCocycle E X κ) (H : IsCompactDivisor s)

example : moduleEulerChar (divisorModule s A) - moduleEulerChar (divisorStructureModule s) =
    H.degree d A :=
  H.moduleEulerChar_sub_structure d A

example : (finrank ℂ (moduleCohomology (divisorModule s A) 0) : ℤ) -
    finrank ℂ (moduleCohomology (divisorModule s A) 1) =
    H.degree d A + 1 - arithmeticGenus s :=
  H.riemannRoch d A

example (r : ℕ) :
    2 * moduleEulerChar (divisorModule (L.powSection s r) A) =
      (r : ℤ) * (2 * moduleEulerChar (divisorModule s A) - (r - 1 : ℤ) * H.degree d L) :=
  H.moduleEulerChar_multiple d A r

variable [PreconnectedSpace X] (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))]

example : arithmeticGenus (fiberDivisorSection hp b) =
    (finrank ℂ (moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 1) : ℤ) :=
  arithmeticGenus_eq_finrank_fiber hp b hpr hc d

example : (D.multiplicity : ℤ) ∣
    (finrank ℂ (moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 1) : ℤ) - 1 :=
  D.multiplicity_dvd_finrank_sub_one hp b hpr hc d

variable [CompactSpace X] [CompactSpace B] [ConnectedSpace B]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))

example : finrank ℂ (moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 1) =
    (regularFiberAtlas e hp c hd).genus :=
  finrank_divisorStructure_fiber_eq_genus hp c hc e hd b

example (hg : (regularFiberAtlas e hp c hd).genus = 0) : D.multiplicity = 1 :=
  D.multiplicity_eq_one_of_genus_zero hp b hc e c hd hg

example (hg : (regularFiberAtlas e hp c hd).genus = 1) (k : ℤ) :
    finrank ℂ (moduleCohomology (divisorModule D.primitiveSection (D.primitiveLine.power k)) 1) =
      if (D.multiplicity : ℤ) ∣ k then 1 else 0 :=
  D.finrank_normalPower_of_genus_one hp b hc e c hd hg k

end CompactRiemannRoch

noncomputable section ReducedMultipleFiber

open CategoryTheory
open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))

open CurveDivisor


variable (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))] (d : finrank ℂ E = 2)
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections}
  (A : LineCocycle E X κ) (H : IsCompactDivisor s)

example (hn : H.IsNumericallyConnected d)
    (hz : ∀ i, (H.componentDivisor i).degree d A = 0)
    (ht : ¬ Nonempty (divisorStructureModule s ≅ divisorModule s A)) :
    1 ≤ arithmeticGenus s :=
  H.arithmeticGenus_pos_of_nontrivial d A hn hz ht

variable (hm : 1 < D.multiplicity)

example (hr : L.IsReducedSection s (p ⁻¹' {b})) : 1 ≤ arithmeticGenus s :=
  D.arithmeticGenus_pos_of_reduced_fiber hp b hpr hc d hr hm

variable [CompactSpace X] (hmin : IsRelativelyMinimal E p)
  (hk : D.degree d (canonicalLine E X) = 0)

example : D.primitiveLine.IsReducedSection D.primitiveSection (p ⁻¹' {b}) :=
  D.primitive_isReduced_of_multiple hp b hc d hmin hk hm

example (i : ↥(divisorComponents (fiberDivisorSection hp b))) : D.weight i = D.multiplicity :=
  D.weight_eq_multiplicity_of_multiple hp b hc d hmin hk hm i

variable [PreconnectedSpace X] [CompactSpace B] [ConnectedSpace B]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hg : (regularFiberAtlas e hp c hd).genus = 1)

example : D.primitiveLine.IsReducedSection D.primitiveSection (p ⁻¹' {b}) :=
  D.primitive_isReduced_of_genus_one hp b hc e c hd hg hmin hm

example (i : ↥(divisorComponents (fiberDivisorSection hp b))) : D.weight i = D.multiplicity :=
  D.weight_eq_multiplicity_of_genus_one hp b hc e c hd hg hmin hm i

end ReducedMultipleFiber

noncomputable section SmoothFiberCoefficient

open CategoryTheory Function IsManifold

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))

open CurveDivisor


variable (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))] (d : finrank ℂ E = 2)
  {κ : Type*} (A : LineCocycle ℂ B κ)
  {n : ℕ} {f : (D.primitiveLine.power n).Hom ((A.pullback hp).homLine (canonicalLine E X))}
  (hf : ∀ x, p x = b → f.val x ≠ 0)
  (hg : arithmeticGenus D.primitiveSection = 1)

example {w : X → ℂ}
    (hw : ((canonicalLine E X).tensor D.primitiveLine).IsSectionAlong (p ⁻¹' {b}) w)
    (hn : ∃ x ∈ p ⁻¹' {b}, w x ≠ 0) :
    D.multiplicity ∣ n+1 :=
  D.multiplicity_dvd_of_adjoint_frame hp b hpr hc A hf hw hn

example (hn : n < D.multiplicity)
    (h : finrank ℂ (moduleCohomology
      (divisorModule D.primitiveSection ((canonicalLine E X).tensor D.primitiveLine)) 0) ≠ 0) :
    n + 1 = D.multiplicity :=
  D.coefficient_of_adjoint hp b hpr hc d A hf hn h

example (hn : n < D.multiplicity)
    (hs : IsDefiningSection D.primitiveSection (p ⁻¹' {b})) :
    n + 1 = D.multiplicity :=
  D.coefficient_of_defining hp b hpr hc d A hf hg hn hs

example (hn : n+1 < D.multiplicity) :
    Subsingleton (moduleCohomology (divisorModule D.primitiveSection
      ((canonicalLine E X).tensor D.primitiveLine)) 1) :=
  D.adjoint_subsingleton_of_small_coefficient hp b hpr hc d A hf hg hn

example [CompactSpace X] (hm : IsRelativelyMinimal E p) (hn : n < D.multiplicity)
    (hs : 1 < D.multiplicity → IsSmoothHypersurface ℂ E (p ⁻¹' {b})) :
    n + 1 = D.multiplicity :=
  D.coefficient_of_smooth hp b hc d A hf hm hn hs

end SmoothFiberCoefficient

noncomputable section SmoothEllipticFormula

open CategoryTheory Function IsManifold CurveDivisor
open Module LineCocycle Matrix

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  [T2Space X] [CompactSpace X] [PreconnectedSpace X] [Nontrivial B]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) {S : Set B} (hS : S.Finite)
  (hd : ∀ b ∉ S, ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : ∀ b ∉ S, IsConnected (p ⁻¹' {b}))

example (hg : ∀ b, ∀ hb : b ∉ S, (regularFiberAtlas e hp b (hd b hb)).genus = 1)
    (hm : IsRelativelyMinimal E p) :
    ∃ (A : LineCocycle ℂ B B) (φ : A.moduleSheaf ≅
        (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
      (Q : Function.locallyFinsupp B ℚ),
      (∀ b, HasProportionalFiberAt hp (evaluationHom hp φ.hom) b (Q b)) ∧
      (∀ x, p x ∉ S → (evaluationHom hp φ.hom).val x ≠ 0) ∧
      (∀ b ∉ S, Q b = 0) ∧
      (∀ (b : B) (D : IsCompactDivisor (fiberDivisorSection hp b))
        [Fintype ↥(divisorComponents (fiberDivisorSection hp b))],
        (1 < D.multiplicity → IsSmoothHypersurface ℂ E (p ⁻¹' {b})) →
        Q b = 1 - (D.multiplicity : ℚ)⁻¹ ∧
        ∃ f : (D.primitiveLine.power (↑(D.multiplicity-1 : ℕ))).Hom
          ((A.pullback hp).homLine (canonicalLine E X)),
          f.mapSections (D.primitiveLine.powSection D.primitiveSection (D.multiplicity-1)) =
            evaluationHom hp φ.hom ∧
          ∀ x, f.val x = 0 → p x ∈ S \ {b}) ∧
      ∀ k : ℕ, Nonempty ((roundedLine A Q k).moduleSheaf ≅
        (holomorphicPushforward hp).obj ((canonicalLine E X).power k).moduleSheaf) ∧
        plurigenus E X k = finrank ℂ (roundedLine A Q k).sections :=
  exists_elliptic_formula_smooth_multiple hp e hS hd hc hg hm

end SmoothEllipticFormula

noncomputable section NormalizationInterpolation

open Module LineCocycle holomorphicGerms

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set X} {i : B → X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B]
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections}
  (h : IsCurveNormalization E S i) (d : finrank ℂ E = 2)
  (hr : L.IsReducedSection s S) (K : LineCocycle E X κ)

open CategoryTheory Limits

variable (hz : Subsingleton (moduleCohomology (divisorModule s K) 1))


example (u : ∀ x : X, ∀ y : ↥(i ⁻¹' {x}), holomorphicGerms ℂ y.val) :
    ∃ t : (K.pullback h.holomorphic).sections, ∀ x, ∃ a : holomorphicGerms E x,
      ∀ y : ↥(i ⁻¹' {x}), sectionGerm t y.val - u x y = fiberPullback h.holomorphic x a y :=
  h.exists_section_mod_fiberPullback d hr K hz u

example (w : B → ℂ) :
    ∃ t : (K.pullback h.holomorphic).sections, ∀ b c, i b = i c →
      t.val b - t.val c = w b - w c :=
  h.exists_section_branch_differences d hr K hz w

variable {m : ℕ} (hm : 0 < m) {w : X → ℂ}
  (hw : (K.power m).IsSectionAlong S w) (hn : ∀ x ∈ S, w x ≠ 0)

example (x : X) : ExtendsEqualValues h.holomorphic x :=
  h.extendsEqualValues_of_torsion d hr K hz hm hw hn x

example {x : X} (hx : x ∈ S) : Nat.card ↥(i ⁻¹' {x}) = h.delta x + 1 :=
  h.card_eq_delta_add_one_of_torsion d hr K hz hm hw hn hx

end NormalizationInterpolation

noncomputable section MultipleFiberExtension

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hc : ∀ z, IsConnected (p ⁻¹' {z}))

open CurveDivisor

variable (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))] (d : finrank ℂ E = 2)

variable [CompactSpace X] (hmin : IsRelativelyMinimal E p)
  (hk : D.degree d (canonicalLine E X) = 0) (hm : 1 < D.multiplicity)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y] [CompactSpace Y] {i : Y → X}
  (hi : IsCurveNormalization E (p ⁻¹' {b}) i)


example : Subsingleton (moduleCohomology (divisorModule D.primitiveSection D.primitiveLine) 1) :=
  D.subsingleton_normal_one hp b hc d hk hm

example (x : X) : holomorphicGerms.ExtendsEqualValues hi.holomorphic x :=
  D.extendsEqualValues_of_multiple hp b hc d hmin hk hm hi x

end MultipleFiberExtension

noncomputable section BranchDirections

open Module holomorphicGerms

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [IsManifold 𝓘(ℂ,E) ∞ X]
  {i : B → X} {x : X}
  [FiniteDimensional ℂ E] [T2Space X] {S : Set X}
  (h : IsCurveNormalization E S i) (d : finrank ℂ E = 2)
  (he : ∀ x, ExtendsEqualValues h.holomorphic x)

example (x : X) :
    LinearIndependent ℂ (fun b : ↥(i ⁻¹' {x}) ↦ modelDifferential ℂ E i b.val 1) :=
  (he x).linearIndependent h.holomorphic

example (b : B) : Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b) :=
  (he (i b)).injective_branch h.holomorphic rfl

example (b : B) (hn : ¬ IsHolomorphicSliceAt ℂ ℂ E S (i b)) :
    ∃! c, i c = i b ∧ c ≠ b :=
  h.existsUnique_partner d he hn

example (hx : x ∈ S) : IsHolomorphicSliceAt ℂ ℂ E S x ∨ IsOrdinaryDoublePointAt E S x :=
  h.smooth_or_node d he hx

end BranchDirections

noncomputable section MultipleFiberNodes

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hc : ∀ z, IsConnected (p ⁻¹' {z}))

open CurveDivisor

variable (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))] (d : finrank ℂ E = 2)

variable [CompactSpace X] (hmin : IsRelativelyMinimal E p)
  (hk : D.degree d (canonicalLine E X) = 0) (hm : 1 < D.multiplicity)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y] [CompactSpace Y] {i : Y → X}
  (hi : IsCurveNormalization E (p ⁻¹' {b}) i)

example {x : X} (hx : p x = b)
    (hn : ¬ IsHolomorphicSliceAt ℂ ℂ E (p ⁻¹' {b}) x) : hi.delta x = 1 :=
  D.delta_of_singular_multiple hp b hc d hmin hk hm hi hx hn

example [PreconnectedSpace X] [CompactSpace B] [ConnectedSpace B]
    (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
    (hd : ∀ y, p y = c → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p y))
    (hg : (regularFiberAtlas e hp c hd).genus = 1) {x : X} (hx : p x = b) :
    IsHolomorphicSliceAt ℂ ℂ E (p ⁻¹' {b}) x ∨ IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x :=
  D.smooth_or_node_of_genus_one hp b hc hmin hm e c hd hg hx

end MultipleFiberNodes

noncomputable section NodalAdjunction

open Function Module holomorphicGerms LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [IsManifold 𝓘(ℂ,E) ∞ X] {i : B → X}
  [FiniteDimensional ℂ E] {S : Set X} {ι : Type*} {L : LineCocycle E X ι}
  {s : L.sections} (h : IsCurveNormalization E S i) (d : finrank ℂ E = 2)
  (hr : L.IsReducedSection s S) (he : ∀ x, ExtendsEqualValues h.holomorphic x)

example (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)
    (hinj : ∀ b, Injective (modelDifferential ℂ E i b)) (hz : ∀ b, s.val (i b) = 0)
    (e : Basis (Fin 2) ℂ E) (b : B) (v : E) :
    (branchAdjunction s e hi hinj hz).val b *
      planeArea e (modelDifferential ℂ E i b 1) v = sectionDifferential s (i b) v :=
  branchMultiplier_eq s e hi hinj hz b v

example (b : B) :
    (h.nodalAdjunction d hr he).val b ≠ 0 ↔ IsHolomorphicSliceAt ℂ ℂ E S (i b) :=
  h.nodalAdjunction_ne_zero_iff d hr he b

example {b c : B} (hc : i c = i b) (hn : c ≠ b) :
    (h.nodalAdjunction d hr he).val b = 0 :=
  h.nodalAdjunction_eq_zero_of_partner d hr he hc hn

example {b c : B} (hc : i c = i b) (hn : c ≠ b) :
    sectionDifferential (h.nodalAdjunction d hr he) b 1 =
      -sectionDifferential (h.nodalAdjunction d hr he) c 1 :=
  (h.nodalAdjunction_derivatives d hr he hc hn).2

example [T2Space X] {b : B} (hb : (h.nodalAdjunction d hr he).val b = 0) :
    ∃! c, i c = i b ∧ c ≠ b :=
  h.nodalAdjunction_partner d hr he hb

example [T2Space X] {b : B} (hb : (h.nodalAdjunction d hr he).val b = 0) :
    sectionDifferential (h.nodalAdjunction d hr he) b 1 ≠ 0 :=
  h.nodalAdjunction_simple d hr he hb

end NodalAdjunction

noncomputable section SimpleResidues

open Function LineCocycle

variable {B : Type} {ι : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {L : LineCocycle ℂ B ι} {w : (canonicalLine ℂ B).Hom L}

example (s t : L.sections) (b : B) :
    (wronskian s t).val b = t.val b * sectionDifferential s b 1 -
      s.val b * sectionDifferential t b 1 := wronskian_apply s t b

example {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ∞ Y]
    {f : Y → B} (hf : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ f) (y : Y) (hy : w.val (f y) = 0) :
    sectionDifferential (pullbackCanonicalHom hf w) y 1 = sectionDifferential w (f y) 1 :=
  sectionDifferential_pullbackCanonicalHom hf w y hy

variable [T2Space B] [CompactSpace B] (hw : ∀ x, w.val x = 0 → sectionDifferential w x 1 ≠ 0)

example [ConnectedSpace B] (hL : L.degree = 0) {b : B} (hb : w.val b = 0) :
    curveGenus B = 0 ∧ ∃ c, b ≠ c ∧ {x | w.val x = 0} = {b,c} :=
  two_zeros_of_simple hL hw hb

example [ConnectedSpace B] (hL : L.degree = 0) (t : L.sections)
    {b c : B} (hb : w.val b = 0) (hc : w.val c = 0) (hn : b ≠ c) :
    t.val b / sectionDifferential w b 1 + t.val c / sectionDifferential w c 1 = 0 :=
  two_point_residues hL hw t hb hc hn

example (ht : L.IsTorsion) (t : L.sections) {b : B} (hb : w.val b = 0) :
    ∃! c, c ∈ connectedComponent b ∧ w.val c = 0 ∧ c ≠ b ∧
      t.val b / sectionDifferential w b 1 + t.val c / sectionDifferential w c 1 = 0 :=
  existsUnique_residue_partner ht hw t hb

example (hL : L.IsTorsion) (t : L.sections) (T : Finset B) (hT : ∀ b, b ∈ T ↔ w.val b = 0) :
    ∑ b ∈ T, t.val b / sectionDifferential w b 1 = 0 :=
  sum_simple_residues hL hw t T hT

end SimpleResidues

noncomputable section NodalAdjointCohomology

open CategoryTheory Function IsManifold
open Module holomorphicGerms LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [IsManifold 𝓘(ℂ,E) ∞ X] {i : B → X}
  [FiniteDimensional ℂ E] [T2Space X] {S : Set X} {ι : Type*} {L : LineCocycle E X ι}
  {s : L.sections} (h : IsCurveNormalization E S i) (d : finrank ℂ E = 2)
  (hr : L.IsReducedSection s S) (he : ∀ x, ExtendsEqualValues h.holomorphic x)

  [CompactSpace B] [T2Space B]
  (ht : (((canonicalLine E X).tensor L).pullback h.holomorphic).IsTorsion)

example (hz : Subsingleton (moduleCohomology (divisorModule s ((canonicalLine E X).tensor L)) 1)) :
    IsSmoothHypersurface ℂ E S :=
  h.smooth_of_subsingleton_adjoint d hr he ht hz

example (D : IsCompactDivisor s) (hS : IsConnected S) (hn : D.IsNumericallyConnected d)
    (hg : arithmeticGenus s = 1)
    (hd : ∀ j : ↥(divisorComponents s), (D.componentDivisor j).degree d
      ((canonicalLine E X).tensor L) = 0) :
    Nonempty (divisorStructureModule s ≅ divisorModule s ((canonicalLine E X).tensor L)) :=
  h.trivial_adjoint_of_genus_one d hr he ht D hS hn hg hd

end NodalAdjointCohomology

noncomputable section EllipticFiberCoefficient

open CategoryTheory Function IsManifold
open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  [CompactSpace X] (hc : ∀ z, IsConnected (p ⁻¹' {z}))

open CurveDivisor

variable (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))] (d : finrank ℂ E = 2)
  {κ : Type*} (A : LineCocycle ℂ B κ)
  {n : ℕ} {f : (D.primitiveLine.power n).Hom ((A.pullback hp).homLine (canonicalLine E X))}
  (hf : ∀ x, p x = b → f.val x ≠ 0)
  (hmin : IsRelativelyMinimal E p)

example (hm : 1 < D.multiplicity) :
    Nonempty (divisorStructureModule D.primitiveSection ≅
      divisorModule D.primitiveSection ((canonicalLine E X).tensor D.primitiveLine)) :=
  D.trivial_adjoint_of_multiple_factor hp b hc d A hf hmin hm

example : D.multiplicity ∣ n + 1 :=
  D.multiplicity_dvd_of_fiber_factor hp b hc d A hf hmin

example (hn : n < D.multiplicity) : n + 1 = D.multiplicity :=
  D.coefficient_of_fiber_factor hp b hc d A hf hmin hn

end EllipticFiberCoefficient

noncomputable section EllipticDirectImageFormula

open CategoryTheory Function IsManifold CurveDivisor
open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  [T2Space X] [CompactSpace X] [PreconnectedSpace X] [Nontrivial B]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) {S : Set B} (hS : S.Finite)
  (hd : ∀ b ∉ S, ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : ∀ b ∉ S, IsConnected (p ⁻¹' {b}))

example (hg : ∀ b, ∀ hb : b ∉ S, (regularFiberAtlas e hp b (hd b hb)).genus = 1)
    (hm : IsRelativelyMinimal E p) :
    ∃ (A : LineCocycle ℂ B B) (φ : A.moduleSheaf ≅
        (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
      (Q : Function.locallyFinsupp B ℚ),
      (∀ b, HasProportionalFiberAt hp (evaluationHom hp φ.hom) b (Q b)) ∧
      (∀ x, p x ∉ S → (evaluationHom hp φ.hom).val x ≠ 0) ∧
      (∀ b ∉ S, Q b = 0) ∧
      (∀ (b : B) (D : IsCompactDivisor (fiberDivisorSection hp b))
        [Fintype ↥(divisorComponents (fiberDivisorSection hp b))],
        Q b = 1 - (D.multiplicity : ℚ)⁻¹ ∧
        ∃ f : (D.primitiveLine.power (↑(D.multiplicity-1 : ℕ))).Hom
          ((A.pullback hp).homLine (canonicalLine E X)),
          f.mapSections (D.primitiveLine.powSection D.primitiveSection (D.multiplicity-1)) =
            evaluationHom hp φ.hom ∧
          ∀ x, f.val x = 0 → p x ∈ S \ {b}) ∧
      ∀ k : ℕ, Nonempty ((roundedLine A Q k).moduleSheaf ≅
        (holomorphicPushforward hp).obj ((canonicalLine E X).power k).moduleSheaf) ∧
        plurigenus E X k = finrank ℂ (roundedLine A Q k).sections :=
  exists_elliptic_formula hp e hS hd hc hg hm

end EllipticDirectImageFormula

noncomputable section EllipticCanonicalWithMultiplicities

open CategoryTheory Function IsManifold CurveDivisor
open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [T2Space X] [CompactSpace X] [PreconnectedSpace X] [Nontrivial B]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c}))

example (hs : Surjective p) : fiberMultiplicity hp hs c = 1 :=
  fiberMultiplicity_regular hp hs c hd

example (hs : Surjective p) : (multipleFiberValues hp hs).Finite :=
  finite_multipleFiberValues hp hs

example (hs : Surjective p) (b : B) :
    0 < multipleFiberCorrection hp hs b ↔ 1 < fiberMultiplicity hp hs b :=
  multipleFiberCorrection_pos_iff hp hs b

example (hs : Surjective p) (x : X) :
    (multipleFiberSection hp hs).val x = 0 ↔ 1 < fiberMultiplicity hp hs (p x) :=
  multipleFiberSection_zero_iff hp hs x

example (hs : Surjective p) (b : B) :
    ∃ f : ((line (point b)).pullback hp).Iso
      ((primitiveFiberLine hp hs b).power (fiberMultiplicity hp hs b)),
      f.sectionsEquiv (fiberDivisorSection hp b) =
        (primitiveFiberLine hp hs b).powSection (primitiveFiberSection hp hs b)
          (fiberMultiplicity hp hs b) :=
  primitiveFiberLine_power hp hs b

include hc in
example (b : B) (hb : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    (regularFiberAtlas e hp b hb).genus = (regularFiberAtlas e hp c hd).genus :=
  genus_regularFiber_eq hp b e c hd hc hb

include hc in
example (hg : (regularFiberAtlas e hp c hd).genus = 1) (hm : IsRelativelyMinimal E p) :
    ∃ (hs : Surjective p) (A : LineCocycle ℂ B B) (φ : A.moduleSheaf ≅
        (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
      (ψ : ((A.pullback hp).tensor (multipleFiberLine hp hs)).Iso (canonicalLine E X)),
      ψ.toHomLine.sectionsEquiv (multipleFiberSection hp hs) = evaluationHom hp φ.hom ∧
      ∀ k : ℕ, plurigenus E X k =
        finrank ℂ (roundedLine A (multipleFiberCorrection hp hs) k).sections := by
  obtain ⟨hs,A,φ,ψ,he,_,h⟩ := exists_elliptic_canonical_formula hp e c hd hc hg hm
  exact ⟨hs,A,φ,ψ,he,fun k ↦ (h k).2⟩

end EllipticCanonicalWithMultiplicities

namespace IntegratedRootExample

open Function TopologicalSpace IsManifold

open DirectImage

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hsurj hc

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] (e : E ≃ₗ[ℂ] F × ℂ)
  (a : RiemannSphere) (hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (ha : bettiNumber ↥(p ⁻¹' {a}) 1 = 2)

variable (hq : let A := regularFiberAtlas e hp a hd
      letI := A.chartedSpace
      Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {a}) 1) ≤ 1)

include hq hd ha in
example (hb : bettiNumber X 2 = 0) (b : RiemannSphere)
    (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b})) (O : Opens RiemannSphere) (ho : b ∈ O) :
    ∃ (τ : ℂ) (hτ : 0 < τ.im) (W : Opens RiemannSphere), b ∈ W ∧ W ≤ O ∧
      ∃ (f : C(↥(fiberTube hp.continuous W),
          AddAction.orbitRel.Quotient (normalizedPeriodPair hτ).lattice ℂ))
        (D : RootPresentation E (fun x : fiberTube hp.continuous W ↦ curveParameter b (p x.val))),
        D.IsNormalization ∧ IsConnected (D.parameter ⁻¹' {0}) ∧
        ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f ∧ Bijective (RationalCohomology.pullback f 1) ∧
        ∀ S ∈ analyticComponents E (D.parameter ⁻¹' {0}), SurjOn (f ∘ D.projection) S univ := by
  obtain ⟨τ, hτ, hm⟩ := exists_normalized_ellipticMap_sphere hp hsurj hc e a hd ha hq hb
  obtain ⟨W, hw, hwo, _, _, _, f, D, _, hn, _, hz, _, hs, _, hf, hbij, _⟩ := hm b hi O ho
  exact ⟨τ, hτ, W, hw, hwo, f, D, hn, hz, hf, hbij, fun S hS ↦ (hs S hS).2⟩

end IntegratedRootExample

namespace IntegratedReductionExample

open Function TopologicalSpace IsManifold

open DirectImage

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] (e : E ≃ₗ[ℂ] F × ℂ)
  (hF : ∀ a : RiemannSphere, ∀ hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
    let A := regularFiberAtlas e hp a hd
    letI := A.chartedSpace
    IsBiellipticSurface F ↥(p ⁻¹' {a}))

include hsurj hF in
example (hb : bettiNumber X 2 = 0) (b : RiemannSphere)
    (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b})) (O : Opens RiemannSphere) (ho : b ∈ O) :
    ∃ (τ : ℂ) (hτ : 0 < τ.im) (W : Opens RiemannSphere), b ∈ W ∧ W ≤ O ∧
      ∃ (f : C(↥(fiberTube hp.continuous W),
          AddAction.orbitRel.Quotient (normalizedPeriodPair hτ).lattice ℂ))
        (D : RootPresentation E (fun x : fiberTube hp.continuous W ↦ curveParameter b (p x.val))),
        D.IsNormalization ∧ IsConnected (D.parameter ⁻¹' {0}) ∧
        12 ∈ trivialDegrees E D.Cover ∧
        IsBiellipticPairOffZero e D.parameter (f ∘ D.projection) ∧
        ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f ∧ Bijective (RationalCohomology.pullback f 1) ∧
        ∀ S ∈ analyticComponents E (D.parameter ⁻¹' {0}), SurjOn (f ∘ D.projection) S univ := by
  obtain ⟨τ, hτ, hm⟩ := exists_bielliptic_reduction_sphere hp hsurj e hF hb
  obtain ⟨W, hw, hwo, _, _, _, f, D, _, hn, _, hz, _, hs, _, ht, hpair, hf, hbij, _⟩ := hm b hi O ho
  exact ⟨τ, hτ, W, hw, hwo, f, D, hn, hz, ht, hpair, hf, hbij, fun S hS ↦ (hs S hS).2⟩

include hsurj hF in
example (hb₁ : firstBettiNumber X = 0) (hb₂ : bettiNumber X 2 = 0) :
    ∃! b, ¬ IsIrreducibleAnalyticSubset E (p ⁻¹' {b}) := by
  obtain ⟨b, _, _, hb, h⟩ := unique_reducible_fiber_bielliptic_sphere hp hsurj e hF hb₁ hb₂
  exact ⟨b, hb, fun c hc ↦ by_contra fun hn ↦ hc (h c hn)⟩

end IntegratedReductionExample

namespace CyclicPeriodExample

example {A : Type*} [AddCommGroup A] (w : A →+ ℤ) {u v : A}
    (hv : v ∈ AddSubgroup.closure {u}) (h : w v = w u) (hn : w u ≠ 0) : v = u :=
  eq_of_mem_cyclic_of_period_eq w hv h hn

end CyclicPeriodExample

section FiberFirstBoundaryTests

open CategoryTheory Function IsManifold LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)

example :
    moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 1 ≃ₗ[ℂ]
      moduleStalk (higherDirectImage hp (divisorStructureModule (fiberDivisorSection hp b)) 1) b :=
  fiberFirstGermEquiv hp b

variable [PreconnectedSpace X] (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))

include hpr hc in
example : Function.Exact (moduleStalkMap b (fiberIdealFirstMap hp b))
    (firstImageFiberRestriction hp b) :=
  exact_firstImageFiberRestriction hp b hpr hc

example : fiberIdealFirstCokernel hp b ≃ₗ[ℂ] LinearMap.ker (fiberFirstBoundary hp b hpr hc) :=
  fiberIdealCokernelEquiv hp b hpr hc

include hpr hc in
example : Surjective (firstImageFiberRestriction hp b) ↔
    Function.Injective (moduleStalkMap b (fiberIdealSecondMap hp b)) :=
  surjective_firstImageFiberRestriction_iff hp b hpr hc

variable [T2Space X] (d : finrank ℂ E = 2)

include hpr hc d in
example : Mono (fiberIdealFirstMap hp b) :=
  mono_fiberIdealFirstMap hp b hpr hc d

include hpr hc d in
example (y : B) (hy : y ≠ b) : Bijective (moduleStalkMap y (fiberIdealFirstMap hp b)) :=
  bijective_fiberIdealFirstMap_off hp b hpr hc d y hy

variable [CompactSpace X] [CompactSpace B] [ConnectedSpace B] (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (c : B) (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))

include hc in
example : finrank ℂ (fiberIdealFirstCokernel hp b) +
    finrank ℂ (LinearMap.ker (moduleStalkMap b (fiberIdealSecondMap hp b))) =
      (regularFiberAtlas e hp c hd).genus :=
  finrank_fiberIdealFirstCokernel_add_ker_eq_genus hp b hc e c hd

include hc in
example (hg : (regularFiberAtlas e hp c hd).genus = 1) :
    finrank ℂ (fiberIdealFirstCokernel hp b) ≤ 1 ∧
      (finrank ℂ (fiberIdealFirstCokernel hp b) = 1 ↔
        Surjective (firstImageFiberRestriction hp b)) :=
  finrank_fiberIdealFirstCokernel_of_genus_one hp b hc e c hd hg

end FiberFirstBoundaryTests

section SecondImageTests

open CategoryTheory CategoryTheory.Limits Function IsManifold LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)} (b : B)

example (hs : ∀ x, p x ≠ b → Subsingleton (moduleStalk A x)) :
    moduleCohomology A 2 ≃ₗ[ℂ] moduleStalk (higherDirectImage hp A 2) b :=
  secondImageGermEquivOfFiber hp hs

example [CompactSpace B] (hA : IsCoherent A) (hpr : IsProperMap p) :
    Surjective (moduleSecondEdge hp A) :=
  hA.surjective_moduleSecondEdge_curve hp hpr

example [CompactSpace B] (hA : IsCoherent A) (hpr : IsProperMap p)
    (hz : IsZero (higherDirectImage hp A 2)) :
    moduleCohomology A 2 ≃ₗ[ℂ] moduleCohomology (higherDirectImage hp A 1) 1 :=
  hA.secondDirectImageEquiv_curve hp hpr hz

variable [PreconnectedSpace X] (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))
  (d : finrank ℂ E = 2)

include hpr hc d in
example : IsZero (higherDirectImage hp (divisorStructureModule (fiberDivisorSection hp b)) 2) :=
  isZero_secondImage_fiberQuotient hp b hpr hc d

include hpr hc d in
example (y : B) : Surjective (moduleStalkMap y (fiberIdealSecondMap hp b)) :=
  surjective_fiberIdealSecondMap hp b hpr hc d y

include hpr hc d in
example : Epi (fiberIdealSecondMap hp b) :=
  epi_fiberIdealSecondMap hp b hpr hc d

end SecondImageTests

section FiberImageParameterTests

open CategoryTheory Function IsManifold TopologicalSpace holomorphicGerms
open OpenImage Oka.Stein.Open Oka.Grauert.Locality
open scoped moduleStalk

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  {D : Opens B} (i : D ≤ (CurveDivisor.line (CurveDivisor.point b)).domain b) (hb : b ∈ D)

include i in
example (q : ℕ) : Nonempty (restrict D (holomorphicHigherDirectImage hp q) ≅
    restrict D (higherDirectImage hp (fiberIdealModule hp b) q)) := by
  exact ⟨(exists_fiberImageEquation hp b i q).choose⟩

example (q : ℕ) :
    ∃ e : restrict D (holomorphicHigherDirectImage hp q) ≅
        restrict D (higherDirectImage hp (fiberIdealModule hp b) q),
      e.hom ≫ (resF D _).map (fiberIdealMap hp b q) =
        (localScalar (fiberParameter b i)).app (restrict D (holomorphicHigherDirectImage hp q)) :=
  exists_fiberImageEquation hp b i q

example (q : ℕ) :
    ∃ σ : moduleStalk (holomorphicHigherDirectImage hp q) b →
        moduleStalk (higherDirectImage hp (fiberIdealModule hp b) q) b,
      Bijective σ ∧
        ∀ v, moduleStalkMap b (fiberIdealMap hp b q) (σ v) = ofOpen ℂ hb (fiberParameter b i) • v :=
  exists_bijective_fiberIdealStalkMap hp b i hb q

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [PreconnectedSpace X]
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z})) (d : finrank ℂ E = 2)

include hpr hc d in
example : Injective (fun v : moduleStalk (holomorphicFirstDirectImage hp) b ↦
    ofOpen ℂ hb (fiberParameter b i) • v) :=
  injective_smul_fiberParameter_first hp b i hpr hc d hb

include hpr hc d in
example : Surjective (fun v : moduleStalk (holomorphicHigherDirectImage hp 2) b ↦
    ofOpen ℂ hb (fiberParameter b i) • v) :=
  surjective_smul_fiberParameter_second hp b i hpr hc d hb

end FiberImageParameterTests

section FirstImageBaseChangeTests

open CategoryTheory CategoryTheory.Limits Function IsManifold LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  [PreconnectedSpace X] (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))
  (d : Module.finrank ℂ E = 2)

variable {ι : Type} (L : LineCocycle ℂ B ι)

include hpr hc d

example : IsZero (holomorphicHigherDirectImage hp 2) :=
  isZero_holomorphicSecondDirectImage hp hpr hc d

example : IsZero (higherDirectImage hp (L.pullback hp).moduleSheaf 2) :=
  L.isZero_secondDirectImage_pullback hp hpr hc d

example [CompactSpace B] :
    holomorphicCohomology E X 2 ≃ₗ[ℂ] moduleCohomology (holomorphicFirstDirectImage hp) 1 :=
  holomorphicSecondDirectImageEquiv hp hpr hc d

example [CompactSpace B] :
    (L.pullback hp).cohomology 2 ≃ₗ[ℂ]
      moduleCohomology (higherDirectImage hp (L.pullback hp).moduleSheaf 1) 1 :=
  L.secondImageEquiv_pullback hp hpr hc d

example : fiberFirstBoundary hp b hpr hc = 0 :=
  fiberFirstBoundary_eq_zero hp b hpr hc d

example : Surjective (firstImageFiberRestriction hp b) :=
  surjective_firstImageFiberRestriction hp b hpr hc d

example : moduleFiber (holomorphicFirstDirectImage hp) b ≃ₗ[ℂ]
    moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 1 :=
  firstImageBaseChange hp b hpr hc d

example (v : moduleStalk (holomorphicFirstDirectImage hp) b) :
    firstImageBaseChange hp b hpr hc d (moduleFiberMap _ b v) =
      firstImageFiberRestriction hp b v :=
  firstImageBaseChange_apply hp b hpr hc d v

example : Injective (fun v : moduleStalk (holomorphicFirstDirectImage hp) b ↦
    holomorphicGerms.parameter b • v) :=
  injective_parameter_holomorphicFirstDirectImage hp b hpr hc d

omit hpr d in
example [CompactSpace X] [CompactSpace B] [ConnectedSpace B] (e : E ≃ₗ[ℂ] ℂ × ℂ)
    (c : B) (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    finrank ℂ (moduleFiber (holomorphicFirstDirectImage hp) b) =
      (regularFiberAtlas e hp c hd).genus :=
  finrank_moduleFiber_holomorphicFirstDirectImage hp b hc e c hd

end FirstImageBaseChangeTests

section FirstImageLineTests

open CategoryTheory Function IsManifold TopologicalSpace HolomorphicModule LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  [PreconnectedSpace X] (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))
  (d : Module.finrank ℂ E = 2)

include hpr hc d in
example : (holomorphicFirstDirectImage hp).IsLocallyFree :=
  isLocallyFree_holomorphicFirstDirectImage hp hpr hc d

include hpr hc d in
example (c : B) :
    arithmeticGenus (fiberDivisorSection hp b) = arithmeticGenus (fiberDivisorSection hp c) :=
  arithmeticGenus_fiber_eq_of_proper hp b hpr hc d c

variable {D : Opens B} {I : Type} [Fintype I] {s : I → onOpen (holomorphicFirstDirectImage hp) D}
  (hs : IsFreeTuple s) (hb : b ∈ D)

include hs hb in
example : Basis I ℂ (moduleFiber (holomorphicFirstDirectImage hp) b) :=
  hs.fiberBasis hb

include hs hb hpr hc d in
example : Fintype.card I =
    finrank ℂ (moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 1) :=
  card_firstImage_freeTuple hp b hpr hc d hb hs

variable [PreconnectedSpace B] (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hconn : IsConnected (p ⁻¹' {c}))

include hpr hconn

example : finrank ℂ (moduleFiber (holomorphicFirstDirectImage hp) b) =
    (regularFiberAtlas e hp c hd).genus :=
  firstImageRank_of_one_regularFiber hp hpr e c hd hconn b

example : arithmeticGenus (fiberDivisorSection hp b) =
    ((regularFiberAtlas e hp c hd).genus : ℤ) :=
  arithmeticGenus_fiber_of_one_regularFiber hp b hpr e c hd hconn

example (hg : (regularFiberAtlas e hp c hd).genus = 1) :
    Nonempty (FrameCover (holomorphicFirstDirectImage hp) B) :=
  nonempty_firstImage_frameCover hp hpr e c hd hconn hg

example (hg : (regularFiberAtlas e hp c hd).genus = 1) :
    ∃ R : LineCocycle ℂ B B, Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage hp) :=
  exists_firstImageLine_of_genus_one hp hpr e c hd hconn hg

end FirstImageLineTests

section HigherImageRestrictionTests

open CategoryTheory TopologicalSpace Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality
open OpenImage HolomorphicModule

variable {E F : Type} {X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace F Y] {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {A C : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {U V : Opens Y}

local notation "πp" => TopCat.ofHom (ContinuousMap.mk p hp.continuous)
local notation "res" => Oka.Stein.Open.restrict

example {W : Opens X} (g : res W A ⟶ res W C) :
    g ≫ (resF W _).map (inclusionUnit W C) = (resF W _).map (globalRepresentative g) :=
  globalRepresentative_eq g

variable {W T : Opens X}

example (i : T ≤ W) :
    IsIso ((resF T _).map (inclusionUnit W A)) :=
  isIso_inclusionUnit i A

variable (e : res (pre πp U) A ≅ res (pre πp U) C)
  (k : res (pre πp V) A ≅ res (pre πp V) C)
  (i : V ≤ U) (h : RestrictsTo e.hom (pre_le πp i) k.hom) (q : ℕ)

include h in
example : RestrictsTo (imageMap (holomorphicStructureMap hp) U q e.hom) i
    (imageMap (holomorphicStructureMap hp) V q k.hom) :=
  imageMap_restrictsTo _ q i h

include h in
example (s : onOpen (higherDirectImage hp A q) V) :
    equivOn (imageIso (holomorphicStructureMap hp) U q e) i s =
      equivOn (imageIso (holomorphicStructureMap hp) V q k) le_rfl s :=
  equivOn_imageIso_restrict hp q i e k h s

variable {ι : Type} (D : ι → Opens X) (hd : ∀ x : X, ∃ l, x ∈ D l)
  (a : ∀ l, res (D l) A ≅ res (D l) C)
  (ha : ∀ (l m : ι) ⦃T : Opens X⦄ (hl : T ≤ D l) (hm : T ≤ D m) (s : onOpen A T),
    equivOn (a l) hl s = equivOn (a m) hm s)

include hd ha in
example : A ≅ C :=
  glueIso D hd a ha

example {W : Opens X} (l : ι) (hl : W ≤ D l) (s : onOpen A W) :
    (show onOpen C W from (glueIso D hd a ha).hom.val.app (Opposite.op W) s) =
      equivOn (a l) hl s :=
  glueIso_hom_apply D hd a ha l hl s

end HigherImageRestrictionTests

section HigherProjectionTests

open CategoryTheory TopologicalSpace Opposite OpenImage LineCocycle

variable {E F ι κ ν : Type} {X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace F Y] {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  (K : LineCocycle E X κ) (L : LineCocycle F Y ι) (q : ℕ) {U : Opens Y} {i j : ι}
  {R : LineCocycle F Y ν} (φ : R.moduleSheaf ≅ higherDirectImage hp K.moduleSheaf q)

example (hi : U ≤ L.domain i) (hj : U ≤ L.domain j) (s : R.sectionsOn U) :
    R.tensorFrameEquiv L hi s = L.frameFactor hi hj • R.tensorFrameEquiv L hj s :=
  R.tensorFrameEquiv_change L hi hj s

include φ in
example : (R.tensor L).moduleSheaf ≅ higherDirectImage hp (K.tensor (L.pullback hp)).moduleSheaf q :=
  K.higherProjectionIso hp L q φ

example (h : U ≤ L.domain i) (s : R.sectionsOn U) :
    (K.higherProjectionIso hp L q φ).hom.val.app (op U) (R.tensorFrameEquiv L h s) =
      equivOn (K.tensorImageFrameIso hp L q h) le_rfl (φ.hom.val.app (op U) s) :=
  K.higherProjectionIso_apply hp L q φ h s

example (ψ : R.moduleSheaf ≅ higherDirectImage hp
    (SheafOfModules.unit (holomorphicStructureSheaf E X)) q) (n : ℕ) :
    moduleCohomology (higherDirectImage hp (L.pullback hp).moduleSheaf q) n ≃ₗ[ℂ]
      (R.tensor L).cohomology n :=
  L.pullbackImageCohomologyEquiv hp q ψ n

end HigherProjectionTests

section EllipticPullbackTests

open CategoryTheory Function IsManifold LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) [PreconnectedSpace X] [CompactSpace B]
  (hpr : IsProperMap p)

include hpr

example {ι ν : Type} (L : LineCocycle ℂ B ι) {R : LineCocycle ℂ B ν}
    (φ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp) (hc : ∀ z, IsConnected (p ⁻¹' {z}))
    (d : finrank ℂ E = 2) :
    (L.pullback hp).cohomology 2 ≃ₗ[ℂ] (R.tensor L).cohomology 1 :=
  L.secondPullbackEquiv hp φ hpr hc d

example [PreconnectedSpace B] (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
    (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFiberAtlas e hp c hd).genus = 1) :
    ∃ R : LineCocycle ℂ B B, Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage hp) ∧
      ∀ {ι : Type} (L : LineCocycle ℂ B ι),
        Nonempty ((R.tensor L).moduleSheaf ≅ higherDirectImage hp (L.pullback hp).moduleSheaf 1) ∧
        Nonempty ((L.pullback hp).cohomology 2 ≃ₗ[ℂ] (R.tensor L).cohomology 1) :=
  exists_elliptic_pullback_comparison hp hpr e c hd hc hg

end EllipticPullbackTests

section CanonicalImageCriterionTests

open CategoryTheory Function IsManifold LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  {ι κ ν : Type} (L : LineCocycle ℂ B ι) {A : LineCocycle ℂ B ν} {R : LineCocycle ℂ B κ}
  (α : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)

example (a : L.Hom A) : L.directLineHomEquiv hp α a =
    (evaluationHom hp α.hom).comp (a.pullback hp) :=
  L.directLineHomEquiv_apply hp α a

example [Nonempty B] : evaluationHom hp α.hom ≠ 0 :=
  evaluationHom_ne_zero_of_iso hp α

variable [T2Space B] [T2Space X] [CompactSpace B] [ConnectedSpace B] [PreconnectedSpace X]
  (φ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp) (hpr : IsProperMap p)
  (hc : ∀ z, IsConnected (p ⁻¹' {z})) (d : finrank ℂ E = 2)

include φ hpr hc d

example : L.Hom (R.homLine (canonicalLine ℂ B)) ≃ₗ[ℂ] Dual ℂ ((L.pullback hp).cohomology 2) :=
  L.secondPullbackDual hp φ hpr hc d

example : Nontrivial (((R.homLine (canonicalLine ℂ B)).pullback hp).cohomology 2) :=
  nontrivial_secondPullback_firstImageDual hp φ hpr hc d

include α

example : Nonempty (A.Iso (R.homLine (canonicalLine ℂ B))) ↔
    Nontrivial ((A.pullback hp).cohomology 2) ∧
      Nontrivial (((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X)) :=
  canonicalImageIso_iff_two_twists hp φ hpr hc d α

example : Nonempty (A.Iso (R.homLine (canonicalLine ℂ B))) ↔ ∀ {ι : Type} (T : LineCocycle ℂ B ι),
    Nonempty ((T.pullback hp).Hom (canonicalLine E X) ≃ₗ[ℂ] Dual ℂ ((T.pullback hp).cohomology 2)) :=
  canonicalImageIso_iff_pullbackDuality hp φ hpr hc d α

omit α hc d φ in
example [Nontrivial B] (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
    (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (h : IsConnected (p ⁻¹' {c})) (hg : (regularFiberAtlas e hp c hd).genus = 1) :
    ∃ A R : LineCocycle ℂ B B,
      Nonempty (A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf) ∧
      Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage hp) ∧
      (Nonempty (A.Iso (R.homLine (canonicalLine ℂ B))) ↔
        Nontrivial ((A.pullback hp).cohomology 2) ∧
        Nontrivial (((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))) :=
  exists_elliptic_image_criterion hp hpr e c hd h hg

end CanonicalImageCriterionTests

section FirstLerayExactTests

open CategoryTheory IsManifold

variable {E F : Type} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace B] [ChartedSpace F B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  (A : SheafOfModules.{0} (holomorphicStructureSheaf E X))

example : Function.Injective (moduleBaseEdge hp A) :=
  injective_moduleBaseEdge hp

example : Function.Exact (moduleBaseEdge hp A) (moduleFirstEdge hp A) :=
  moduleBaseEdge_exact hp

example : moduleCohomology ((holomorphicPushforward hp).obj A) 1 ≃ₗ[ℂ]
    LinearMap.ker (moduleFirstEdge hp A) :=
  moduleBaseEdgeEquiv hp

example (a : moduleCohomology ((holomorphicPushforward hp).obj A) 1) :
    (moduleBaseEdgeEquiv hp a).val = moduleBaseEdge hp A a :=
  moduleBaseEdgeEquiv_apply hp a

end FirstLerayExactTests

section FirstLerayCurveTests

open CategoryTheory Function IsManifold

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) [CompactSpace B]
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)} (hpr : IsProperMap p)

include hpr

example (hA : IsCoherent A) :
    Function.Injective (moduleBaseEdge hp A) ∧
    Function.Exact (moduleBaseEdge hp A) (moduleFirstEdge hp A) ∧
    Surjective (moduleFirstEdge hp A) :=
  hA.firstExact_curve hp hpr

example (hA : IsCoherent A) :
    finrank ℂ (moduleCohomology A 1) =
      finrank ℂ (moduleCohomology ((holomorphicPushforward hp).obj A) 1) +
      finrank ℂ (moduleCohomology (higherDirectImage hp A 1) 0) :=
  hA.finrank_first_curve hp hpr

variable [Nontrivial B] [PreconnectedSpace X] (hs : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hs hc

omit [T2Space X] in
example : finrank ℂ (LinearMap.ker (holomorphicFirstEdge hp)) = curveGenus B :=
  finrank_ker_holomorphicFirstEdge hp hpr hs hc

example {ι : Type} {R : LineCocycle ℂ B ι} (φ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp) :
    finrank ℂ (holomorphicCohomology E X 1) = curveGenus B + finrank ℂ R.sections :=
  finrank_holomorphicCohomology_one_of_line hp hpr hs hc φ

end FirstLerayCurveTests

section FiberImageCohomologyTests

open CategoryTheory Limits

variable {E F X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace B] [ChartedSpace F B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)}

example (h₀ : ∀ k, Subsingleton (moduleCohomology ((holomorphicPushforward hp).obj A) (k+2)))
    (hz : ∀ q : ℕ, 2 ≤ q → IsZero (higherDirectImage hp A q)) (n : ℕ) :
    moduleCohomology A (n+2) ≃ₗ[ℂ] moduleCohomology (higherDirectImage hp A 1) (n+1) :=
  higherCohomologyFirstImageEquiv hp h₀ hz n

example [T1Space B] (b : B) (hs : ∀ x, p x ≠ b → Subsingleton (moduleStalk A x)) (q : ℕ) :
    moduleCohomology A q ≃ₗ[ℂ] moduleStalk (higherDirectImage hp A q) b :=
  imageGermEquivOfFiber hp hs q

end FiberImageCohomologyTests

section FirstImageDegreeTests

open CategoryTheory Limits IsManifold Function LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [PreconnectedSpace X] (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))
  (d : finrank ℂ E = 2) {ι κ : Type} (L : LineCocycle ℂ B ι)

include hpr hc d

example (q : ℕ) (hq : 2 ≤ q) : IsZero (holomorphicHigherDirectImage hp q) :=
  isZero_holomorphicHigherDirectImage hp hpr hc d q hq

example (q : ℕ) (hq : 2 ≤ q) : IsZero (higherDirectImage hp (L.pullback hp).moduleSheaf q) :=
  L.isZero_higherDirectImage_pullback_surface hp hpr hc d q hq

variable [CompactSpace B] [Nontrivial B]

example : structureEulerChar E X =
    structureEulerChar ℂ B - moduleEulerChar (holomorphicFirstDirectImage hp) :=
  structureEulerChar_of_surface_to_curve hp hpr hc d

variable {R : LineCocycle ℂ B κ} (φ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)

include φ

omit d in
example : finrank ℂ ((L.pullback hp).cohomology 1) =
    finrank ℂ (L.cohomology 1) + finrank ℂ (R.tensor L).sections :=
  L.finrank_first_pullback hp hpr (fun b ↦ (hc b).nonempty)
    (fun b _ ↦ (hc b).isPreconnected) φ

variable [ConnectedSpace B]

example : structureEulerChar E X = -R.degree :=
  structureEulerChar_eq_neg_degree_firstImage hp hpr hc d φ

example : (L.pullback hp).holomorphicEulerChar = structureEulerChar E X :=
  L.holomorphicEulerChar_pullback_eq_structure hp hpr hc d φ

example : (R.homLine (canonicalLine ℂ B)).degree =
    2 * (curveGenus B : ℤ) - 2 + structureEulerChar E X :=
  degree_firstImage_hom_canonicalLine hp hpr hc d φ

omit hc d φ in
example (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
    (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (h : IsConnected (p ⁻¹' {c})) (hg : (regularFiberAtlas e hp c hd).genus = 1) :
    ∃ R : LineCocycle ℂ B B, Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage hp) ∧
      finrank ℂ (holomorphicCohomology E X 1) = curveGenus B + finrank ℂ R.sections ∧
      finrank ℂ (holomorphicCohomology E X 2) = finrank ℂ (R.cohomology 1) ∧
      structureEulerChar E X = -R.degree ∧
      (R.homLine (canonicalLine ℂ B)).degree =
        2 * (curveGenus B : ℤ) - 2 + structureEulerChar E X :=
  exists_elliptic_firstImage_invariants hp hpr e c hd h hg

end FirstImageDegreeTests

section PowerResidueTests

open Filter Metric Polynomial
open scoped Topology

variable {m a : ℕ} {F G u : ℂ → ℂ}

example (hm : 0 < m) {r : ℝ} (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ F (closedBall 0 r)) :
    AnalyticOnNhd ℂ (powerResidue m F) (ball 0 (r ^ m)) :=
  analyticOnNhd_powerResidue hm hr hF

example (F : ℂ → ℂ) : powerResidue 2 F 0 = deriv F 0 := by
  simp [powerResidue_zero, iteratedDeriv_one]

example (hm : 0 < m) (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) :
    powerResidue m (fun z ↦ G (z ^ m) * F z) = G * powerResidue m F :=
  powerResidue_mul_comp_pow hm hF hG

example (ha : a < m) (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), F z = z ^ a * u z) :
    powerResidue m (fun z ↦ F z * (z ^ (m - 1 - a) / u z)) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 1 :=
  powerResidue_normalize ha hu0 he hu.continuousAt

example (hm : 0 < m) (hF : AnalyticAt ℂ F 0) :
    (∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ powerResidue m (F * G) 0 ≠ 0) ↔
      analyticOrderAt F 0 < m := exists_powerResidue_ne_zero_iff hm hF

example (hm : 0 < m) (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) :
    (∀ H : ℂ → ℂ, AnalyticAt ℂ H 0 → powerResidue m (F * H) 0 = powerResidue m (G * H) 0) ↔
      ∃ K : ℂ → ℂ, AnalyticAt ℂ K 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), F z - G z = z ^ m * K z :=
  powerResidue_mul_eq_iff hm hF hG

example {ι : Type*} (s : Finset ι) (n : ι → ℕ) (f : ι → ℂ → ℂ)
    (hn : ∀ i ∈ s, 0 < n i) (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0)
    (he : ∃ᶠ t in 𝓝[≠] (0 : ℂ), (∑ i ∈ s, ∑ z ∈ nthRootsFinset (n i) t,
      f i z / ((n i : ℂ) * z ^ (n i - 1))) = 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∑ i ∈ s, powerResidue (n i) (f i) t = 0 :=
  sum_powerResidue_eventuallyEq s n f hn hf (G := fun _ ↦ 0) analyticAt_const he

end PowerResidueTests

section HorizontalResidueTests

open Function LineCocycle Filter
open scoped Topology

example {f g : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (hg0 : g a = 0) (hd : deriv g a ≠ 0) :
    TauCeti.Contour.residue (fun z ↦ f z / g z) a = f a / deriv g a :=
  residue_of_simple_denominator hf hg hg0 hd .rfl

section

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {ι : Type*} {L : LineCocycle ℂ B ι}
variable (η : (canonicalLine ℂ B).sections) (u s : L.sections)

example (b : B) : deriv (sectionChart s b) (chartAt ℂ b b) = sectionDifferential s b 1 :=
  deriv_sectionChart s b

example {b : B} (hb : s.val b = 0) (hd : sectionDifferential s b 1 ≠ 0) :
    (ratioForm η u s).residue b = η.val b * u.val b / sectionDifferential s b 1 :=
  ratioForm_residue η u s hb hd

example [CompactSpace B] [T2Space B] (T : Finset B) (hT : ∀ b, b ∈ T ↔ s.val b = 0)
    (hd : ∀ b ∈ T, sectionDifferential s b 1 ≠ 0) :
    ∑ b ∈ T, η.val b * u.val b / sectionDifferential s b 1 = 0 :=
  sum_section_residues η u s T hT hd

end

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
variable {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  {i : C → M} {b : B} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) (hc : ∀ x, p (i x) = b)
  (hdi : ∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i x))
  (hdp : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p (i x)))
variable {ι : Type*} {L : LineCocycle E M ι} (s : L.sections)
variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  {j : D → M} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hz : ∀ y, s.val (j y) = 0)
  (hdj : ∀ y, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  (hds : ∀ y, Surjective (sectionDifferential s (j y)))
variable (η : (canonicalLine E M).sections) (v : (L.pullback hj).sections)

example (y : D) :
    (residueForm e s hj hz hdj hds η v).val y =
      -(normalDeterminant e (modelDifferential ℂ E j y) (sectionDifferential s (j y)) *
        (η.val (j y) * v.val y)) :=
  residueForm_apply e s hj hz hdj hds η v y

example {x : C} {y : D} (hxy : i x = j y) (ht : modelDifferential ℂ ℂ (p ∘ j) y 1 ≠ 0) :
    (fiberOneForm e hp hi hc hdi hdp η).val x * v.val y /
        sectionDifferential (L.pullbackSections hi s) x 1 =
      (residueForm e s hj hz hdj hds η v).val y / modelDifferential ℂ ℂ (p ∘ j) y 1 :=
  fiber_residue_eq_horizontal e hp hi hc hdi hdp s hj hz hdj hds η v hxy ht

include hp in
example [T2Space M] (hk : IsCompact (p ⁻¹' {b}))
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (T : Finset D) (hT : ∀ y, y ∈ T ↔ p (j y) = b) (hjj : InjOn j T)
    (hout : ∀ x, p x = b → s.val x = 0 → x ∈ range j)
    (ht : ∀ y ∈ T, modelDifferential ℂ ℂ (p ∘ j) y 1 ≠ 0)
    (hn : ∑ y ∈ T, (residueForm e s hj hz hdj hds η v).val y /
      modelDifferential ℂ ℂ (p ∘ j) y 1 ≠ 0) :
    ¬ ∃ u : L.sections, ∀ y ∈ T, u.val (j y) = v.val y :=
  fun h ↦ hn (sum_residues_of_lift e hp s hj hz hdj hds η v b hk hd T hT hjj hout ht h)

end HorizontalResidueTests

section FiniteTraceTests

open LineCocycle Function Filter TauCeti.RiemannSurface
open scoped Topology

section

variable {D B : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {q : D → B} {b : B}
variable [T2Space D] (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hc : IsClosedMap q)
  (hf : ∀ t, (q ⁻¹' {t}).Finite)
variable (η : (canonicalLine ℂ D).sections)

example (T : Finset D) (hT : ∀ x, x ∈ T ↔ q x = b)
    (ht : ∀ x, q x = b → modelDifferential ℂ ℂ q x 1 ≠ 0) :
    (differentialTrace hq hc hf η).val b =
      ∑ x ∈ T, η.val x / modelDifferential ℂ ℂ q x 1 :=
  differentialTrace_apply hq hc hf η ht T hT

example (a : HolomorphicFunction ℂ B) :
    differentialTrace hq hc hf (holomorphicPullback hq a • η) = a • differentialTrace hq hc hf η :=
  differentialTrace_smul hq hc hf a η

example (ξ : (canonicalLine ℂ B).sections)
    (he : ∀ t, (∀ x, q x = t → modelDifferential ℂ ℂ q x 1 ≠ 0) →
      ∀ T : Finset D, (∀ x, x ∈ T ↔ q x = t) →
      ξ.val t = ∑ x ∈ T, η.val x / modelDifferential ℂ ℂ q x 1) :
    ξ = differentialTrace hq hc hf η :=
  differentialTrace_unique hq hc hf η ξ he

variable [Fintype ↥(q ⁻¹' {b})] (A : FiberPowerCharts q b)

example : (canonicalLine ℂ B).coeff (differentialTrace hq hc hf η).val b =ᶠ[𝓝 b]
    A.traceCoefficient η := differentialTrace_coeff hq hc hf A η

example : (differentialTrace hq hc hf η).val b =
    ∑ i : ↥(q ⁻¹' {b}), powerResidue (localMultiplicity q i.val) (A.coefficient η i) 0 :=
  differentialTrace_center hq hc hf A η

example (i : ↥(q ⁻¹' {b})) (hz : ∀ k, k ≠ i → A.coefficient η k =ᶠ[𝓝 (0 : ℂ)] 0) :
    (differentialTrace hq hc hf η).val b =
      powerResidue (localMultiplicity q i.val) (A.coefficient η i) 0 :=
  differentialTrace_center_single hq hc hf A η i hz

end

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
variable {ι : Type*} {L : LineCocycle E M ι} (s : L.sections)
variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  {j : D → M} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hz : ∀ y, s.val (j y) = 0)
  (hdj : ∀ y, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  (hds : ∀ y, Surjective (sectionDifferential s (j y)))

variable [T2Space D] (hcl : IsClosedMap (p ∘ j)) (hf : ∀ t, ((p ∘ j) ⁻¹' {t}).Finite)
variable (η : (canonicalLine E M).sections) (v : (L.pullback hj).sections)

example (a : HolomorphicFunction ℂ B) :
    residueTrace e hp s hj hz hdj hds hcl hf (holomorphicPullback hp a • η) v =
      a • residueTrace e hp s hj hz hdj hds hcl hf η v :=
  residueTrace_smul_left e hp s hj hz hdj hds hcl hf a η v

example (a : HolomorphicFunction ℂ B) :
    residueTrace e hp s hj hz hdj hds hcl hf η (holomorphicPullback (hp.comp hj) a • v) =
      a • residueTrace e hp s hj hz hdj hds hcl hf η v :=
  residueTrace_smul_right e hp s hj hz hdj hds hcl hf a η v

example [T2Space M] (hpr : IsProperMap p) (hjj : Injective j)
    (hs : ∀ x, s.val x = 0 → x ∈ range j) (w : (L.pullback hj).sections)
    (h : ∃ u : L.sections, v - w = L.pullbackSections hj u) :
    residueTrace e hp s hj hz hdj hds hcl hf η v =
      residueTrace e hp s hj hz hdj hds hcl hf η w :=
  residueTrace_eq_of_sub_lift e hp s hj hz hdj hds hcl hf hpr hjj hs η h

end FiniteTraceTests

section OpenResidueTests

open LineCocycle Function CategoryTheory Opposite TopologicalSpace

section

variable {D B : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {q : D → B}
variable [T2Space D] (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hc : IsClosedMap q)
  (hf : ∀ t, (q ⁻¹' {t}).Finite)

example (U : Opens B) (η : (canonicalLine ℂ D).sectionsOn (fiberTube hq.continuous U)) :
    (show (canonicalLine ℂ B).sectionsOn U from
      (differentialTraceHom hq hc hf).val.app (op U) η) = differentialTraceOn hq hc hf U η :=
  differentialTraceHom_app hq hc hf U η

example {U V : Opens B} (h : U ≤ V)
    (η : (canonicalLine ℂ D).sectionsOn (fiberTube hq.continuous V)) :
    differentialTraceOn hq hc hf U ((canonicalLine ℂ D).restrictSections
      (show fiberTube hq.continuous U ≤ fiberTube hq.continuous V from fun _ hy ↦ h hy) η) =
    (canonicalLine ℂ B).restrictSections h (differentialTraceOn hq hc hf V η) :=
  differentialTraceOn_restrict hq hc hf h η

end

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
variable {ι : Type*} {L : LineCocycle E M ι} (s : L.sections)
variable {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  {j : D → M} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hz : ∀ y, s.val (j y) = 0)
  (hdj : ∀ y, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  (hds : ∀ y, Surjective (sectionDifferential s (j y)))

variable [T2Space D] (hcl : IsClosedMap (p ∘ j)) (hf : ∀ t, ((p ∘ j) ⁻¹' {t}).Finite)
variable (η : (canonicalLine E M).sections)
variable (U : Opens B) (ξ : (canonicalLine E M).sectionsOn (fiberTube hp.continuous U))
  (v : (L.pullback hj).sectionsOn (fiberTube (hp.comp hj).continuous U))

example (a : HolomorphicFunction ℂ U) :
    residueTraceOn e hp s hj hz hdj hds hcl hf U
      (holomorphicPullback (contMDiff_tubeProjection hp U) a • ξ) v =
    a • residueTraceOn e hp s hj hz hdj hds hcl hf U ξ v :=
  residueTraceOn_smul_left e hp s hj hz hdj hds hcl hf U a ξ v

example (a : HolomorphicFunction ℂ U) :
    residueTraceOn e hp s hj hz hdj hds hcl hf U ξ
      (holomorphicPullback (contMDiff_tubeProjection (hp.comp hj) U) a • v) =
    a • residueTraceOn e hp s hj hz hdj hds hcl hf U ξ v :=
  residueTraceOn_smul_right e hp s hj hz hdj hds hcl hf U a ξ v

example (w : (L.pullback hj).sections) :
    residueTraceOn e hp s hj hz hdj hds hcl hf U
      ((canonicalLine E M).toOpen (fiberTube hp.continuous U) η)
      ((L.pullback hj).toOpen (fiberTube (hp.comp hj).continuous U) w) =
    (canonicalLine ℂ B).toOpen U (residueTrace e hp s hj hz hdj hds hcl hf η w) :=
  residueTraceOn_toOpen e hp s hj hz hdj hds hcl hf U η w

example :
    (show (canonicalLine ℂ B).sectionsOn U from
      (residueTraceHom e hp s hj hz hdj hds hcl hf η).val.app (op U) v) =
    residueTraceOn e hp s hj hz hdj hds hcl hf U
      ((canonicalLine E M).toOpen (fiberTube hp.continuous U) η) v :=
  residueTraceHom_app e hp s hj hz hdj hds hcl hf η U v

variable [T2Space M] (hpr : IsProperMap p) (hjj : Injective j)
  (hs : ∀ x, s.val x = 0 → x ∈ range j)
include hpr hjj hs

example (u : L.sectionsOn (fiberTube hp.continuous U)) :
    residueTraceOn e hp s hj hz hdj hds hcl hf U ξ
      (L.pullbackOn hj (fiberTube hp.continuous U) u) = 0 :=
  residueTraceOn_pullback e hp s hj hz hdj hds hcl hf hpr hjj hs U ξ u

example :
    (holomorphicPushforward hp).map (L.pullbackUnit hj) ≫
      residueTraceHom e hp s hj hz hdj hds hcl hf η = 0 :=
  pullbackUnit_comp_residueTraceHom e hp s hj hz hdj hds hcl hf η hpr hjj hs

end OpenResidueTests

section PrincipalPartsTests

open LineCocycle LineCocycle.IsDefiningSection CategoryTheory CategoryTheory.Limits
  Opposite TopologicalSpace

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {L : LineCocycle E M ι} {s : L.sections}
  {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D]
  {j : D → M} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hs : IsDefiningSection s (range j))
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (he : Topology.IsClosedEmbedding j)
  (hd : ∀ y, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (hf : ∀ b, ((p ∘ j) ⁻¹' {b}).Finite)
  (η : (canonicalLine E M).sections)

include he hd in
example : (hs.principalPartsSequence hj).ShortExact :=
  hs.shortExact_principalPartsSequence hj he hd

example {U : Opens M} (g : HolomorphicFunction E U) (x : U) :
    ((principalPartsInclusion s).val.app (op U) g : L.sectionsOn U).val x =
      s.val x.val * g x :=
  principalPartsInclusion_apply s g x

example : Mono (principalPartsImage hj hs he hd hp) :=
  mono_principalPartsImage hj hs he hd hp

example : Epi (principalPartsBoundary hj hs he hd hp) ↔
    higherDirectImageMap hp 1 (principalPartsInclusion s) = 0 :=
  epi_principalPartsBoundary_iff hj hs he hd hp

example (hz : IsZero (higherDirectImage hp L.moduleSheaf 1)) :
    Epi (principalPartsBoundary hj hs he hd hp) :=
  epi_principalPartsBoundary hj hs he hd hp hz

variable [T2Space M] (hgen : Epi (principalPartsBoundary hj hs he hd hp))

example (b : B) {u v : moduleStalk ((holomorphicPushforward hp).obj
    ((holomorphicPushforward hj).obj (L.pullback hj).moduleSheaf)) b}
    (h : moduleStalkMap b (principalPartsBoundary hj hs he hd hp) u =
      moduleStalkMap b (principalPartsBoundary hj hs he hd hp) v) :
    moduleStalkMap b (principalPartsTrace hj hs e he hd hp hpr hf η) u =
      moduleStalkMap b (principalPartsTrace hj hs e he hd hp hpr hf η) v :=
  principalPartsTrace_congr hj hs e he hd hp hpr hf η b h

example : principalPartsBoundary hj hs he hd hp ≫
    firstImageResidue hj hs e he hd hp hpr hf η hgen = principalPartsTrace hj hs e he hd hp hpr hf η :=
  principalPartsBoundary_comp_firstImageResidue hj hs e he hd hp hpr hf η hgen

include hgen in
example (b : B) (u : moduleStalk (holomorphicFirstDirectImage hp) b) :
    ∃ (U : Opens B) (hb : b ∈ U)
      (v : (L.pullback hj).sectionsOn (fiberTube (hp.comp hj).continuous U)),
      moduleStalkMap b (principalPartsBoundary hj hs he hd hp) (moduleGerm _ hb v) = u :=
  exists_principalParts_of_epi hj hs he hd hp b hgen u

variable {κ : Type*} {R : LineCocycle ℂ B κ} (φ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)

include φ in
example : IsIso (firstImageResidue hj hs e he hd hp hpr hf η hgen) ↔
    ∀ b : B, ∃ (U : Opens B) (hb : b ∈ U)
      (v : (L.pullback hj).sectionsOn (fiberTube (hp.comp hj).continuous U)),
        (show (canonicalLine ℂ B).sectionsOn U from
          (principalPartsTrace hj hs e he hd hp hpr hf η).val.app (op U) v).val ⟨b,hb⟩ ≠ 0 :=
  isIso_firstImageResidue_iff hj hs e he hd hp hpr hf η hgen φ

include φ hgen in
example (ht : ∀ b : B, ∃ (U : Opens B) (hb : b ∈ U)
      (v : (L.pullback hj).sectionsOn (fiberTube (hp.comp hj).continuous U)),
        (show (canonicalLine ℂ B).sectionsOn U from
          (principalPartsTrace hj hs e he hd hp hpr hf η).val.app (op U) v).val ⟨b,hb⟩ ≠ 0) :
    ∃! ψ : holomorphicFirstDirectImage hp ≅ (canonicalLine ℂ B).moduleSheaf,
      principalPartsBoundary hj hs he hd hp ≫ ψ.hom =
        principalPartsTrace hj hs e he hd hp hpr hf η :=
  existsUnique_firstImageResidue hj hs e he hd hp hpr hf η hgen φ ht

end PrincipalPartsTests

section TraceUnitTests

open LineCocycle LineCocycle.IsDefiningSection CategoryTheory CategoryTheory.Limits
  Opposite TopologicalSpace Filter TauCeti.RiemannSurface
open scoped Topology

section

variable {D B : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {q : D → B} {b : B}

variable [T2Space D] (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q)
  (hc : IsClosedMap q) (hf : ∀ t, (q ⁻¹' {t}).Finite)
  {ι : Type*} {L : LineCocycle ℂ D ι} (a : L.Hom (canonicalLine ℂ D))

include hq hf in
example {x : D} (hx : q x = b) :
    curveOrderAt (curveParameter b ∘ q) x = localMultiplicity q x :=
  curveOrderAt_parameter_comp hq.continuous.continuousAt (hf b) hx

include hc hf in
example (A : FiberPowerCharts q b) (g : ↥(q ⁻¹' {b}) → ℂ → ℂ) (hg : ∀ i, AnalyticAt ℂ (g i) 0) :
    ∃ (U : Opens B) (_ : b ∈ U) (v : L.sectionsOn (fiberTube hq.continuous U)),
      ∀ i : ↥(q ⁻¹' {b}), (L.openCoeff v (L.indexAt i.val) ∘ (A.chart i).symm)
        =ᶠ[𝓝 (0 : ℂ)] g i :=
  exists_openCoeff_powerChart hq hc hf A L g hg

example {x : D} (hx : q x = b)
    (hlt : (L.homLine (canonicalLine ℂ D)).vanishingOrder a x < localMultiplicity q x) :
    ∃ (U : Opens B) (hb : b ∈ U) (v : L.sectionsOn (fiberTube hq.continuous U)),
      (differentialTraceOn hq hc hf U (a.mapOn _ v)).val ⟨b,hb⟩ = 1 :=
  exists_differentialTraceOn_eq_one hq hc hf a hx hlt

example (h : ∀ x, q x = b → localMultiplicity q x ≤ (L.homLine (canonicalLine ℂ D)).vanishingOrder a x)
    {U : Opens B} (hb : b ∈ U) (v : L.sectionsOn (fiberTube hq.continuous U)) :
    (differentialTraceOn hq hc hf U (a.mapOn _ v)).val ⟨b,hb⟩ = 0 :=
  differentialTraceOn_eq_zero_of_le hq hc hf a h hb v

example :
    (∃ (U : Opens B) (hb : b ∈ U) (v : L.sectionsOn (fiberTube hq.continuous U)),
      (differentialTraceOn hq hc hf U (a.mapOn _ v)).val ⟨b,hb⟩ ≠ 0) ↔
      ∃ x, q x = b ∧ (L.homLine (canonicalLine ℂ D)).vanishingOrder a x < localMultiplicity q x :=
  exists_differentialTraceOn_ne_zero_iff hq hc hf a

end

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {L : LineCocycle E M ι} {s : L.sections}
  {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D]
  {j : D → M} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hs : IsDefiningSection s (range j))
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (he : Topology.IsClosedEmbedding j)
  (hd : ∀ y, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (hf : ∀ b, ((p ∘ j) ⁻¹' {b}).Finite)
  (η : (canonicalLine E M).sections)

example (b : B) :
    (∃ (U : Opens B) (hb : b ∈ U)
      (v : (L.pullback hj).sectionsOn (fiberTube (hp.comp hj).continuous U)),
        (show (canonicalLine ℂ B).sectionsOn U from
          (principalPartsTrace hj hs e he hd hp hpr hf η).val.app (op U) v).val ⟨b,hb⟩ ≠ 0) ↔
    ∃ x, (p ∘ j) x = b ∧
      ¬ ∃ g : D → ℂ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g x ∧ ∀ᶠ y in 𝓝 x,
        (canonicalLine E M).coeff η.val (j x) (j y) = g y * curveParameter b (p (j y)) :=
  exists_principalPartsTrace_ne_zero_iff_not_divisible hj hs e he hd hp hpr hf η b

variable [T2Space M] {κ : Type*} {R : LineCocycle ℂ B κ}
  (φ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)

include φ in
example (hgen : Epi (principalPartsBoundary hj hs he hd hp)) :
    IsIso (firstImageResidue hj hs e he hd hp hpr hf η hgen) ↔
    ∀ b, ∃ x, (p ∘ j) x = b ∧
      ((canonicalLine E M).pullback hj).vanishingOrder ((canonicalLine E M).pullbackSections hj η) x <
        localMultiplicity (p ∘ j) x :=
  isIso_firstImageResidue_iff_order hj hs e he hd hp hpr hf η hgen φ

include φ in
example (hv : IsZero (higherDirectImage hp L.moduleSheaf 1))
    (ht : ∀ b, ∃ x, (p ∘ j) x = b ∧
      ((canonicalLine E M).pullback hj).vanishingOrder ((canonicalLine E M).pullbackSections hj η) x <
        localMultiplicity (p ∘ j) x) :
    ∃! ψ : holomorphicFirstDirectImage hp ≅ (canonicalLine ℂ B).moduleSheaf,
      principalPartsBoundary hj hs he hd hp ≫ ψ.hom =
        principalPartsTrace hj hs e he hd hp hpr hf η :=
  existsUnique_firstImageResidue_of_order hj hs e he hd hp hpr hf η φ hv ht

end TraceUnitTests

section FiberLineTests

open CategoryTheory Limits LineCocycle Function TopologicalSpace
open scoped Topology

variable {E X B : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B) (K : LineCocycle E X ι)
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] (hpr : IsProperMap p)
  (hd : Dense {x | (fiberDivisorSection hp b).val x ≠ 0})

omit [T2Space X] in
include hd in
example (q : ℕ) :
    LinearMap.ker (fiberLineRestriction hp b K q) =
      moduleFiberKernel (higherDirectImage hp K.moduleSheaf q) b :=
  ker_fiberLineRestriction hp b K hd q

include hd hpr in
example (hv : Subsingleton (moduleCohomology (divisorModule (fiberDivisorSection hp b) K) 1)) :
    ∀ᶠ y in 𝓝 b, Subsingleton (moduleStalk (higherDirectImage hp K.moduleSheaf 1) y) :=
  eventually_subsingleton_imageStalk_of_subsingleton_fiberLine hp b K hd hpr 1 hv

example (hv : Subsingleton (moduleCohomology (divisorModule (fiberDivisorSection hp b) K) 1))
    (v : moduleStalk (higherDirectImage hp K.moduleSheaf 0) b) :
    fiberLineBaseChangeOfVanishing hp b K hd hpr 0 hv (moduleFiberMap _ b v) =
      fiberLineRestriction hp b K 0 v :=
  fiberLineBaseChangeOfVanishing_apply hp b K hd hpr 0 hv v

variable (d : finrank ℂ E = 2)

example : moduleFiber (higherDirectImage hp K.moduleSheaf 1) b ≃ₗ[ℂ]
    moduleCohomology (divisorModule (fiberDivisorSection hp b) K) 1 :=
  surfaceLineBaseChange hp b K hd hpr d 1 (by decide)

include d hpr hd in
example : Subsingleton (moduleStalk (higherDirectImage hp K.moduleSheaf 1) b) ↔
    Subsingleton (moduleCohomology (divisorModule (fiberDivisorSection hp b) K) 1) :=
  subsingleton_lineImageStalk_surface_iff hp b K hd hpr d 1 (by decide)

include d hpr in
example (hc : ∀ y, Dense {x | (fiberDivisorSection hp y).val x ≠ 0}) :
    IsZero (higherDirectImage hp K.moduleSheaf 2) :=
  isZero_higherDirectImage_line_surface hp K hpr d hc 2 (by decide)

include d hpr in
example (hc : ∀ y, Dense {x | (fiberDivisorSection hp y).val x ≠ 0}) :
    IsOpen {y | Subsingleton (moduleCohomology (divisorModule (fiberDivisorSection hp y) K) 1)} :=
  isOpen_subsingleton_surfaceFiberLine hp K hc hpr d 1 (by decide)

end FiberLineTests

section RegularSectionJumpTests

open Function Filter IsManifold LineCocycle
open scoped Topology

section Products

attribute [local instance] productCharts isManifold_product

variable {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y] [T2Space Y]
  {ι : Type} (L : LineCocycle F Y ι)

private theorem regularSectionDimension_product (b : ℂ) :
    regularFiberSectionDimension
      (contMDiff_product_snd (F := F) (D := ℂ) (X := Y) (B := ℂ))
      (L.pullback (contMDiff_product_fst (F := F) (D := ℂ) (X := Y) (B := ℂ))) b
      (fun x _ ↦ surjective_mfderiv_product_snd x) = finrank ℂ L.sections := by
  let A := regularFiberAtlas (LinearEquiv.refl ℂ (F × ℂ))
    (contMDiff_product_snd (F := F) (D := ℂ) (X := Y) (B := ℂ)) b
    (fun x _ ↦ surjective_mfderiv_product_snd x)
  let := A.chartedSpace
  let := A.isManifold
  let φ := productFiberEquiv F ℂ Y b
  obtain ⟨u,_⟩ := L.exists_cohomologyEquiv_of_equiv φ
  rw [regularFiberSectionDimension_eq_finrank, regularFiberSections_eq _ _ _ _ A]
  exact ((L.pullback φ.contMDiff).cohomologyZero.symm.trans
    ((u 0).symm.trans L.cohomologyZero)).finrank_eq

-- This checks the definition of the locus without the general theorem.
-- For a line from the first factor it is everything or empty.
example :
    let K := L.pullback (contMDiff_product_fst (F := F) (D := ℂ) (X := Y) (B := ℂ))
    let S := {b : ℂ | ∃ hd, 1 ≤ regularFiberSectionDimension
      (contMDiff_product_snd (F := F) (D := ℂ) (X := Y) (B := ℂ)) K b hd}
    S = univ ∨ S = ∅ := by
  intro K S
  rcases Nat.eq_zero_or_pos (finrank ℂ L.sections) with h | h
  · refine Or.inr (eq_empty_of_forall_notMem ?_)
    rintro b ⟨hd,hb⟩
    exact (Nat.not_succ_le_zero 0) (hb.trans_eq ((regularSectionDimension_product L b).trans h))
  · exact Or.inl (eq_univ_of_forall fun b ↦ ⟨fun x _ ↦ surjective_mfderiv_product_snd x,
      h.trans_eq (regularSectionDimension_product L b).symm⟩)

-- The generic dimension of the theorem is the dimension on the factor.
example [CompactSpace Y] :
    ∀ᶠ b : ℂ in codiscrete ℂ, ∀ hd,
      regularFiberSectionDimension
        (contMDiff_product_snd (F := F) (D := ℂ) (X := Y) (B := ℂ))
        (L.pullback (contMDiff_product_fst (F := F) (D := ℂ) (X := Y) (B := ℂ))) b hd =
          finrank ℂ L.sections := by
  obtain ⟨r,_,h⟩ := exists_generic_regularFiberSectionDimension
    (contMDiff_product_snd (F := F) (D := ℂ) (X := Y) (B := ℂ))
    (L.pullback (contMDiff_product_fst (F := F) (D := ℂ) (X := Y) (B := ℂ)))
    isProperMap_snd_of_compactSpace
  obtain ⟨b,hb⟩ := (h.filter_mono (nhdsNE_le_codiscrete (0 : ℂ))).exists
  have hr := (hb fun x _ ↦ surjective_mfderiv_product_snd x).symm.trans
    (regularSectionDimension_product L b)
  simpa only [hr] using h

end Products

-- The square map has the critical value zero and zero-dimensional fibers.
example {ι : Type} (L : LineCocycle ℂ ℂ ι) (hp : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z : ℂ ↦ z ^ 2)) :
    (¬ ∀ x : ℂ, x ^ 2 = 0 → Surjective (mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ ↦ z ^ 2) x)) ∧
      ∃ r : ℕ, ∀ᶠ b in codiscrete ℂ, ∀ hd,
        regularFiberSectionDimension
          hp L b hd = r := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h 0 (by simp) (1 : ℂ)
    rw [mfderiv_eq_fderiv] at hv
    have hz : fderiv ℂ (fun z : ℂ ↦ z ^ 2) 0 = 0 := by
      ext
      simp
    rw [hz] at hv
    exact one_ne_zero (α := ℂ) hv.symm
  · have hpr : IsProperMap (fun z : ℂ ↦ z ^ 2) := by
      apply isProperMap_iff_tendsto_cocompact.mpr
      refine ⟨by fun_prop,?_⟩
      rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff,
        comap_norm_atTop, Metric.cobounded_eq_cocompact]
      simpa only [comp_def, norm_pow] using
        (tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := ℂ))
    obtain ⟨r,_,h⟩ := exists_generic_regularFiberSectionDimension hp L hpr
    exact ⟨r,h⟩

variable {E F M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [PreconnectedSpace B] {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p)

include hpr

-- One regular fiber with vanishing twelfth plurigenus. The exceptional
-- values are closed and discrete in the base, also near critical values.
example (b : B) (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (h : let A := regularFiberAtlas e hp b hd
      letI := A.chartedSpace
      letI := A.isManifold
      finrank ℂ (canonicalPower F ↥(p ⁻¹' {b}) 12) = 0) :
    let S := {c | ∃ hc : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
      let A := regularFiberAtlas e hp c hc
      letI := A.chartedSpace
      letI := A.isManifold
      1 ≤ finrank ℂ (canonicalPower F ↥(p ⁻¹' {c}) 12)}
    IsClosed S ∧ IsDiscrete S := by
  have hz := (regularFiberSectionDimension_canonical e hp 12 b hd).trans h
  simpa only [regularFiberSectionDimension_canonical e hp 12] using
    closed_discrete_regularFiberSections_of_eq_zero hp ((canonicalLine E M).power 12) hpr hd hz

-- One regular fiber without sections makes the generic dimension zero.
example {ι : Type} (L : LineCocycle E M ι) (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (h : regularFiberSectionDimension hp L b hd = 0) :
    ∀ᶠ c in codiscrete B, ∀ hc, regularFiberSectionDimension hp L c hc = 0 := by
  obtain ⟨r,hr,he⟩ := exists_generic_regularFiberSectionDimension hp L hpr
  have hr0 : r = 0 := Nat.le_zero.mp ((hr b hd).trans_eq h)
  simpa only [hr0] using he

omit hpr

section SectionSpaces

variable {E D F M B ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  (L : LineCocycle E M ι) (b : B)
  (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))

example (hc : IsCompact (p ⁻¹' {b})) :
    1 ≤ regularFiberSectionDimension hp L b hd ↔
      ∃ s : regularFiberSections hp L b hd, s ≠ 0 :=
  regularFiberSectionDimension_pos_iff hp L b hd hc

example (h : ∀ x, p x ≠ b) : regularFiberSections hp L b hd = ⊥ :=
  regularFiberSections_eq_bot_of_isEmpty hp L b hd h

example [FiniteDimensional ℂ D] (e : E ≃ₗ[ℂ] F × D) :
    regularFiberSections hp L b hd = (regularFiberAtlas e hp b hd).restrictedSections L :=
  regularFiberSections_eq hp L b hd (regularFiberAtlas e hp b hd)

end SectionSpaces

section EmptyBaseDirectImage

open CategoryTheory LineCocycle
variable {E M B ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [PreconnectedSpace M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [IsEmpty B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (L : LineCocycle E M ι)

include hpr in
example : ∃ A : LineCocycle ℂ B B, Nonempty
    (A.moduleSheaf ≅ (holomorphicPushforward hp).obj L.moduleSheaf) := by
  apply exists_directImageLine_of_regular_rank_one hp hpr
  intro b
  exact isEmptyElim b

end EmptyBaseDirectImage

section EmptyRegularSectionFiber

private theorem emptySectionFiber_regular (x : Fin 0 → ℂ) (hx : (0 : ℂ) = 1) :
    Surjective (mfderiv 𝓘(ℂ, Fin 0 → ℂ) 𝓘(ℂ) (fun _ : Fin 0 → ℂ ↦ (0 : ℂ)) x) := by
  exact (zero_ne_one hx).elim

example {ι : Type} (L : LineCocycle (Fin 0 → ℂ) (Fin 0 → ℂ) ι) :
    regularFiberSectionDimension (contMDiff_const : ContMDiff 𝓘(ℂ, Fin 0 → ℂ) 𝓘(ℂ) ∞
      (fun _ : Fin 0 → ℂ ↦ (0 : ℂ))) L 1 emptySectionFiber_regular = 0 := by
  apply regularFiberSectionDimension_eq_zero_of_isEmpty
  intro x hx
  exact zero_ne_one hx

end EmptyRegularSectionFiber

end RegularSectionJumpTests

section CurveDescentInterfaceTests

open CategoryTheory
variable {E M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Function.Surjective p)

-- Openness and closedness are separate sufficient conditions.
example (ho : IsOpenMap p) (g : B → ℂ) (U : Set B) (hU : IsOpen U) :
    ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ (g ∘ p) (p ⁻¹' U) ↔
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ g U :=
  contMDiffOn_comp_curve_iff hp ho hs hU

example (hclosed : IsClosedMap p) (g : B → ℂ) (U : Set B) (hU : IsOpen U) :
    ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ (g ∘ p) (p ⁻¹' U) ↔
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ g U :=
  contMDiffOn_comp_curve_iff_of_isClosedMap hp hs hclosed hU

variable (ho : IsOpenMap p) (hpr : IsProperMap p)
  (hc : ∀ b, (∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))
  {ι : Type*} (L : LineCocycle ℂ B ι) (U : TopologicalSpace.Opens B)

-- The inverse gives a section on an arbitrary open, including one containing critical values.
example (t : (L.pullback hp).sectionsOn (fiberTube hp.continuous U)) : L.sectionsOn U :=
  (L.curvePullbackEquivOn hp ho hs hpr hc U).symm t

example (t : (L.pullback hp).sectionsOn (fiberTube hp.continuous U)) :
    ∃! s : L.sectionsOn U, L.pullbackOn hp U s = t :=
  (L.bijective_pullbackOn_curve hp ho hs hpr hc U).existsUnique t

example (s : L.sectionsOn U) :
    L.curvePullbackEquivOn hp ho hs hpr hc U s = L.pullbackOn hp U s :=
  L.curvePullbackEquivOn_apply hp ho hs hpr hc U s

example (g : HolomorphicFunction ℂ U) :
    curveFunctionsEquiv hp ho hs hpr hc U g =
      holomorphicPullback (contMDiff_tubeProjection hp U) g :=
  curveFunctionsEquiv_apply hp ho hs hpr hc U g

example (g : HolomorphicFunction ℂ U) (x : fiberTube hp.continuous U) :
    (show HolomorphicFunction E (fiberTube hp.continuous U) from
      (curveDirectImageIso hp ho hs hpr hc).hom.val.app (Opposite.op U) g) x =
        g (tubeProjection hp.continuous U x) := by
  exact congrArg (fun f : HolomorphicFunction E (fiberTube hp.continuous U) => f x)
    (curveDirectImageIso_hom_app hp ho hs hpr hc U g)

example : Function.Injective (PicardGroup.pullback hp) :=
  PicardGroup.injective_pullback_curve hp ho hs hpr hc

example : orderOf (L.pullback hp).picardClass = orderOf L.picardClass :=
  L.orderOf_pullback_curve hp ho hs hpr hc

-- A previously supplied model splitting remains usable alongside the new comparison.
example {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (e : E ≃ₗ[ℂ] F × ℂ) :
    Function.Bijective (L.pullbackOn hp U) ∧ Nonempty (E ≃ₗ[ℂ] F × ℂ) :=
  ⟨L.bijective_pullbackOn_curve hp ho hs hpr hc U, ⟨e⟩⟩

end CurveDescentInterfaceTests

section EmptyCurveDescentTests

variable {E M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [IsEmpty B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  {ι : Type*} (L : LineCocycle ℂ B ι) (U : TopologicalSpace.Opens B)

example : Function.Bijective (L.pullbackOn hp U) := by
  have hempty (s : Set B) : s = ∅ := by
    ext b
    exact isEmptyElim b
  have hs : Function.Surjective p := fun b ↦ isEmptyElim b
  have ho : IsOpenMap p := fun s _ ↦ by rw [hempty (p '' s)]; exact isOpen_empty
  have hclosed : IsClosedMap p := fun s _ ↦ by rw [hempty (p '' s)]; exact isClosed_empty
  have hpr : IsProperMap p := isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hp.continuous, hclosed, fun b ↦ isEmptyElim b⟩
  have hc : ∀ b, (∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}) := fun b ↦ isEmptyElim b
  exact L.bijective_pullbackOn_curve hp ho hs hpr hc U

end EmptyCurveDescentTests

section HypersurfaceDimensionExamples
variable {E F M X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] [TopologicalSpace X] [ChartedSpace F X]
  [IsManifold 𝓘(ℂ,F) ∞ X] {i : X → M}
  (d : Module.finrank ℂ E = Module.finrank ℂ F + 1)
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i) (he : Topology.IsClosedEmbedding i)
  (hd : ∀ x, Function.Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x))

example : IsSmoothHypersurface F E (Set.range i) :=
  isSmoothHypersurface_of_closedEmbedding_of_finrank d hi he hd

example [FiniteDimensional ℂ F] {S : Set M} :
    IsSmoothHypersurface F E S ↔
      ∃ (L : LineCocycle E M M) (s : L.sections), LineCocycle.IsDefiningSection s S :=
  isSmoothHypersurface_iff_exists_definingSection_of_finrank d

example [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [IsEmpty X]
    (h : IsSmoothHypersurface F E (Set.range i)) :
    (((canonicalLine E M).tensor h.line).pullback hi).Iso (canonicalLine F X) :=
  h.adjunction hi hd

example [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [IsEmpty X]
    (h : IsSmoothHypersurface F E (Set.range i)) :
    (normalLine hi).Iso (h.line.pullback hi) :=
  h.normalIso hi hd
end HypersurfaceDimensionExamples

section HypersurfaceCoefficientExamples
variable {E F M X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] [TopologicalSpace X] [ChartedSpace F X]
  [IsManifold 𝓘(ℂ,F) ∞ X] {i : X → M}
  (h : IsSmoothHypersurface F E (Set.range i))
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  (hd : ∀ x, Function.Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x))
  (e : E ≃ₗ[ℂ] F × ℂ)

example (x : X) :
    (h.adjunction hi hd).hom.val x * (h.normalIso hi hd).hom.val x = 1 :=
  h.adjunction_mul_normalIso hi hd x

example (x : X) (v : E) :
    ((normalLineProjection e hi hd).comparisonIso (h.normalProjection hi hd)).hom.val x *
        (normalLineProjection e hi hd).project x v = LineCocycle.sectionDifferential h.canonicalSection (i x) v :=
  (normalLineProjection e hi hd).comparisonIso_apply (h.normalProjection hi hd) x v
end HypersurfaceCoefficientExamples

section NormalProjectionDimensionExamples
variable {E F M X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace X] [ChartedSpace F X] {i : X → M}
  (h : IsSmoothHypersurface F E (Set.range i))
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  (hd : ∀ x, Function.Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x))
example (x : X) : (h.normalProjection hi hd).project x =
    LineCocycle.sectionDifferential h.canonicalSection (i x) := h.normalProjection_project hi hd x
end NormalProjectionDimensionExamples

section HypersurfaceLocalEquationExamples
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {S : Set M} (d : Module.finrank ℂ E = Module.finrank ℂ F + 1)
example : IsSmoothHypersurface F E S ↔ ∀ x, ∃ f, IsRegularEquationAt E S f x :=
  isSmoothHypersurface_iff_local_equations_of_finrank d
end HypersurfaceLocalEquationExamples

section HypersurfaceModelIndependenceExamples
variable {E F G M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] {S : Set M}
  (h : IsSmoothHypersurface F E S) (h' : IsSmoothHypersurface G E S)
example : h.line = h'.line := rfl
example : h.canonicalSection = h'.canonicalSection := rfl
end HypersurfaceModelIndependenceExamples

namespace PointBlowupInterfaceTests

open Function
open scoped ComplexGeometry.RiemannSphere
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (d : finrank ℂ E = 2) (a : X)
example : Surjective (BlowupAt.blowdown d a) := BlowupAt.surjective_blowdown d a
example : IsProperMap (BlowupAt.blowdown d a) := BlowupAt.isProperMap_blowdown d a
example : IsPointBlowdown E (BlowupAt.blowdown d a) := BlowupAt.isPointBlowdown d a
example : range (BlowupAt.exceptional d a) = BlowupAt.blowdown d a ⁻¹' {a} :=
  BlowupAt.range_exceptional d a
example [ConnectedSpace X] : ConnectedSpace (BlowupAt d a) := inferInstance
example [IsManifold 𝓘(ℂ,E) ∞ X] :
    (BlowupAt.awayDiffeomorph d a).source = BlowupAt.blowdown d a ⁻¹' {a}ᶜ :=
  BlowupAt.awayDiffeomorph_source d a
example [IsManifold 𝓘(ℂ,E) ∞ X] :
    IsEmbeddedRationalCurve E (BlowupAt.exceptional d a) := BlowupAt.isEmbeddedRationalCurve d a
example [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] :
    (BlowupAt.isEmbeddedRationalCurve d a).selfIntersection d = -1 := BlowupAt.selfIntersection d a
example [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ,E) ∞ X] :
    bettiNumber (BlowupAt d a) 2 = bettiNumber X 2 + 1 :=
  (BlowupAt.isPointBlowdown d a).bettiNumbers.2
example [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ,E) ∞ X] :
    canonicalSquare (BlowupAt d a) d = canonicalSquare X d - 1 :=
  (BlowupAt.isPointBlowdown d a).canonicalSquare_eq d
variable [IsManifold 𝓘(ℂ,E) ∞ X] (e e' e'' : E ≃L[ℂ] ℂ × ℂ)
example (p : BlowupAt d a) :
    PointBlowup.blowdown e a (BlowupAt.coordinateEquiv d a e p) = BlowupAt.blowdown d a p :=
  BlowupAt.coordinateEquiv_blowdown d a e p
example : BlowupAt.coordinateEquiv d a e '' range (BlowupAt.exceptional d a) =
    range (PointBlowup.exceptional e a) := BlowupAt.coordinateEquiv_exceptional d a e
example : (PointBlowup.coordinateEquiv e e' a).trans (PointBlowup.coordinateEquiv e' e'' a) =
    PointBlowup.coordinateEquiv e e'' a := by
  apply PointBlowup.coordinateEquiv_unique
  intro p
  change PointBlowup.blowdown e'' a (PointBlowup.coordinateEquiv e' e'' a
    (PointBlowup.coordinateEquiv e e' a p)) = _
  rw [PointBlowup.coordinateEquiv_blowdown, PointBlowup.coordinateEquiv_blowdown]
example : (PointBlowup.coordinateEquiv e e' a).symm = PointBlowup.coordinateEquiv e' e a := by
  apply PointBlowup.coordinateEquiv_unique
  intro p
  have h := PointBlowup.coordinateEquiv_blowdown e e' a ((PointBlowup.coordinateEquiv e e' a).symm p)
  simpa using h.symm

example {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] (p : Y → X)
    (hp : IsPointBlowdown E p) : finrank ℂ E = 2 := hp.finrank_eq_two

example {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] (p : Y → X)
    (hp : IsPointBlowdown E p) :
    ∃ (b : X) (φ : Y ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ BlowupAt d b),
      ∀ y, BlowupAt.blowdown d b (φ y) = p y :=
  (isPointBlowdown_iff_exists_blowupAt p d).mp hp

end PointBlowupInterfaceTests

namespace SerreTopTraceExamples

open SerreDuality ANNSComparison FormComparison HermitianMetric

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M]

example {n : ℕ} (d : Module.finrank ℂ E = n) (φ : typedForms E M n n) :
    typedDelBar E M n n φ = 0 := typedDelBar_top E M d φ

example {n : ℕ} (d : Module.finrank ℂ E = n) (φ : typedForms E M n n) :
    topTrace E M d (typedDolbeaultClass E M n n (toTopCycle E M d φ)) =
      integralTopForm E M d φ := by
  simpa only [toTopCycle_apply] using topTrace_typedDolbeaultClass E M d (toTopCycle E M d φ)

example (d : Module.finrank ℂ E = 0) (φ : typedForms E M 0 0) :
    topTrace E M d (typedDolbeaultClass E M 0 0 (toTopCycle E M d φ)) =
      integralTopForm E M d φ := by
  simpa only [toTopCycle_apply] using topTrace_typedDolbeaultClass E M d (toTopCycle E M d φ)

example {n : ℕ} (d : Module.finrank ℂ E = n) (e : E ≃L[ℂ] (Fin n → ℂ))
    (x : moduleCohomology (HolomorphicForm.moduleSheaf E M n) n) :
    topTrace E M d x = canonicalTrace E M e
      (moduleCohomologyMap n (HolomorphicForm.topIso M (coordinateBasis e)).hom x) := by
  -- Align the dimension proofs before reducing the definition of the trace.
  have hd : d = e.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun ℂ) := Subsingleton.elim _ _
  rw [hd]
  exact topTrace_eq_canonicalTrace E M e x

-- Every class on an empty manifold has the zero form as a representative.
example [IsEmpty M] {n : ℕ} (d : Module.finrank ℂ E = n)
    (x : moduleCohomology (HolomorphicForm.moduleSheaf E M n) n) :
    topTrace E M d x = 0 := by
  obtain ⟨c, rfl⟩ := (typedDolbeaultEquiv E M n n).surjective x
  obtain ⟨φ, rfl⟩ := (typedDolbeaultBoundaries E M n n).mkQ_surjective c
  have hz : φ = 0 := Subtype.ext (Subtype.ext (Subtype.ext (funext fun y ↦ isEmptyElim y)))
  change topTrace E M d (typedDolbeaultClass E M n n φ) = 0
  rw [hz, (typedDolbeaultClass E M n n).map_zero, (topTrace E M d).map_zero]

end SerreTopTraceExamples

namespace SerreTraceCoordinateExamples

open SerreDuality

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M]

-- A determinant-one transition preserves the functional on the canonical line.
example {n : ℕ} (e e' : E ≃L[ℂ] (Fin n → ℂ))
    (h : LinearMap.det (e.toContinuousLinearMap ∘L e'.symm.toContinuousLinearMap).toLinearMap = 1) :
    canonicalTrace E M e' = canonicalTrace E M e := by
  apply LinearMap.ext
  intro x
  simpa only [h, one_mul] using canonicalTrace_change E M e e' x

end SerreTraceCoordinateExamples

namespace SerreTopPairingExamples

open SerreDuality ANNSComparison HolomorphicModule CategoryTheory TopologicalSpace


variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [T2Space M] [CompactSpace M] {n : ℕ} (d : Module.finrank ℂ E = n)
  (N : SheafOfModules.{0} (holomorphicStructureSheaf E M)) {r r' : ℕ}
  (hf : HasLocalFrames N r) (hf' : HasLocalFrames N r')

example {q l : ℕ} (h : q + l = n) (x : moduleCohomology N q)
    (y : moduleCohomology (HolomorphicForm.coefficientSheaf n (moduleDual N)) l) :
    topDualityEquiv E M d N hf h x y = topPairing E M d N hf h x y :=
  topDualityEquiv_apply E M d N hf h x y

example {q l : ℕ} (h : q + l = n) :
    topPairing E M d N hf h = topPairing E M d N hf' h :=
  topPairing_eq_of_frames E M d N hf hf' h

example (d : Module.finrank ℂ E = 1) (e : E ≃L[ℂ] (Fin 1 → ℂ))
    (x : moduleCohomology N 1)
    (y : moduleCohomology (HolomorphicForm.coefficientSheaf 1 (moduleDual N)) 0) :
    topDualityEquiv E M d N hf (by omega : 1 + 0 = 1) x y =
      -serreDualityEquiv E M e N hf (by omega : 1 + 0 = 1) x
        (moduleCohomologyEquiv 0
          (HolomorphicForm.coefficientTopIso (coordinateBasis e) (moduleDual N)) y) := by
  have hd : d = e.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun ℂ) := Subsingleton.elim _ _
  rw [hd]
  simpa using topDualityEquiv_eq_serreDualityEquiv E M N hf (by omega : 1 + 0 = 1) e x y

example {q l : ℕ} (h : q + l = n) (e : E ≃L[ℂ] (Fin n → ℂ))
    (x : moduleCohomology N q) (y : moduleCohomology (dualCoefficients E M N) l) :
    serrePairing E M e N hf h x y =
      topPairing E M d N hf h x
        ((moduleCohomologyEquiv l (HolomorphicForm.coefficientTopIso (coordinateBasis e) (moduleDual N))).symm y) := by
  have hd : d = e.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun ℂ) := Subsingleton.elim _ _
  rw [hd, topPairing_eq_serrePairing]
  change _ = serrePairing E M e N hf h x
    ((moduleCohomologyEquiv l (HolomorphicForm.coefficientTopIso (coordinateBasis e) (moduleDual N)))
        ((moduleCohomologyEquiv l (HolomorphicForm.coefficientTopIso (coordinateBasis e) (moduleDual N))).symm y))
  rw [LinearEquiv.apply_symm_apply]

example [IsEmpty M] {q l : ℕ} (h : q + l = n) :
    topDualityEquiv E M d N (r := 0) (fun x ↦ isEmptyElim x) h =
      topDualityEquiv E M d N (r := 1) (fun x ↦ isEmptyElim x) h :=
  topDualityEquiv_eq_of_frames E M d N (r := 0) (fun x ↦ isEmptyElim x)
    (r' := 1) (fun x ↦ isEmptyElim x) h

section CoordinateComparison
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  (X : Type) [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℂ,V) ∞ X]
  [T2Space X] [CompactSpace X] {m : ℕ} (e e' : V ≃L[ℂ] (Fin m → ℂ))
  (A : SheafOfModules.{0} (holomorphicStructureSheaf V X)) {s : ℕ} (ha : HasLocalFrames A s)

example {q l : ℕ} (h : q + l = m) (x : moduleCohomology A q)
    (y : moduleCohomology (dualCoefficients V X A) l) :
    LinearMap.det (e.toContinuousLinearMap ∘L e'.symm.toContinuousLinearMap).toLinearMap *
      serreDualityEquiv V X e' A ha h x y = serreDualityEquiv V X e A ha h x y :=
  serreDualityEquiv_change V X e e' A ha h x y
end CoordinateComparison

end SerreTopPairingExamples

namespace SerreTopLineExamples

open SerreDuality ANNSComparison FormComparison LineCocycle HolomorphicModule
open CategoryTheory TopologicalSpace Filter
open scoped Topology Real ComplexConjugate

section Line
variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) {ι : Type*} (L : LineCocycle E M ι)

-- The coefficient and section comparisons need no compactness or Hausdorff assumption.
example (y : moduleCohomology (HolomorphicForm.coefficientSheaf n (moduleDual L.moduleSheaf)) 0) :
    lineTopSectionsEquiv E M e L y =
      (L.homLine (canonicalLine E M)).cohomologyZero (lineTopCohomologyEquiv E M e L 0 y) :=
  lineTopSectionsEquiv_apply E M e L y

variable [T2Space M] [CompactSpace M]

example (x : L.cohomology n) (s : (L.homLine (canonicalLine E M)).sections) :
    L.topCohomologyEquiv e x s = (-1 : ℂ) ^ n *
      topDualityEquiv E M (e.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun ℂ))
        L.moduleSheaf L.hasLocalFrames (Nat.add_zero n) x ((lineTopSectionsEquiv E M e L).symm s) :=
  topCohomologyEquiv_eq_topDuality E M e L x s
end Line

section Sphere
open ComplexGeometry.RiemannSphere
-- Use the normed-field topology used by the sphere charts.
attribute [-instance] CommCStarAlgebra.toNormedCommRing
variable (χ : ℝ → ℝ) (hs : ContDiff ℝ ∞ χ)
    (h₀ : ∀ᶠ t in 𝓝 (0 : ℝ), χ t = 1) (h₁ : ∀ t : ℝ, 1 ≤ t → χ t = 0)

example (z u v : ℂ) :
    (topLogForm χ hs h₀ h₁).val.val (↑z : RiemannSphere) ![u,v] =
      -((deriv χ (‖z‖ ^ 2) : ℝ) : ℂ) * (conj u * v - conj v * u) :=
  topLogForm_apply χ hs h₀ h₁ z u v

example : integralTopForm ℂ RiemannSphere (Module.finrank_self ℂ) (topLogForm χ hs h₀ h₁) =
      2 * Real.pi * Complex.I := by
  have h := integralTopForm_topLogForm χ hs h₀ h₁
  rw [h]

example : (topLogForm χ hs h₀ h₁).val.val infinity = 0 := topLogForm_infinity χ hs h₀ h₁
example (e : ℂ ≃L[ℂ] (Fin 1 → ℂ)) :
    moduleCohomologyMap 1 (HolomorphicForm.topIso RiemannSphere (coordinateBasis e)).hom
      (typedDolbeaultClass ℂ RiemannSphere 1 1
        (toTopCycle ℂ RiemannSphere (Module.finrank_self ℂ) (topLogForm χ hs h₀ h₁))) =
      -((e 1 0)⁻¹ • sphereLogClass) := by
  have h := topLogForm_class_coordinates e χ hs h₀ h₁
  rw [h]
end Sphere

end SerreTopLineExamples

namespace HarmonicRepresentativeExamples

open ANNSComparison FormComparison HolomorphicModule
open ANNS.ChapterIII.ComplexGeometry HolBundle.Presentation CategoryTheory TopologicalSpace

section Scalar
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [T2Space M] [CompactSpace M] (g : HermitianMetric E M)

example (p : ℕ) (u : moduleCohomology (HolomorphicForm.moduleSheaf E M p) 0) :
    typedDolbeaultClass E M p 0
      ⟨((g.harmonicDolbeaultEquiv p 0).symm u).val,
        g.typedDelBar_of_harmonic ((g.harmonicDolbeaultEquiv p 0).symm u).property⟩ = u := by
  rw [← g.harmonicDolbeaultEquiv_apply, LinearEquiv.apply_symm_apply]

example (p q : ℕ) :
    g.scalarLineHarmonicForms (HermitianMetric.constantMetric E M) p q = g.harmonicForms p q :=
  g.scalarLineHarmonicForms_constant p q

example (h : HermitianMetric.ScalarLineMetric E M) (p q : ℕ)
    (v : g.scalarLineHarmonicForms h p q) : (g.scalarLineCycle h p q v).val = v.val :=
  g.scalarLineCycle_apply h p q v

example (h : HermitianMetric.ScalarLineMetric E M) (p q : ℕ)
    (v : g.scalarLineHarmonicForms h p q) :
    g.scalarLineHarmonicEquiv h p q v = typedDolbeaultClass E M p q (g.scalarLineCycle h p q v) :=
  g.scalarLineHarmonicEquiv_apply h p q v
end Scalar

section Index
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [T2Space M] [CompactSpace M] (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
  {r r' : ℕ} (hf : HasLocalFrames N r) (hf' : HasLocalFrames N r')

example (N' : SheafOfModules.{0} (holomorphicStructureSheaf E M))
    (hN' : HasLocalFrames N' r') (hi : Nonempty (N ≅ N')) :
    dolbeaultOperatorIndex E M N hf = dolbeaultOperatorIndex E M N' hN' :=
  dolbeaultOperatorIndex_eq_of_iso E M N hf N' hN' hi

example : dolbeaultOperatorIndex E M N hf = dolbeaultOperatorIndex E M N hf' :=
  dolbeaultOperatorIndex_eq_of_iso E M N hf N hf' ⟨Iso.refl N⟩
end Index

end HarmonicRepresentativeExamples

namespace BundleDolbeaultExamples

open HolomorphicModule

section Zero
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [T2Space M] [CompactSpace M] (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
  {r s n : ℕ} (hf : HasLocalFrames N r) (hf' : HasLocalFrames N s)
  (e : E ≃L[ℂ] (Fin n → ℂ)) (q : ℕ)
example : Nonempty (BundleMetric E M N hf) := BundleMetric.nonempty E M N hf
example : FiniteDimensional ℂ (moduleCohomology N q) :=
  ANNSComparison.finiteDimensional_cohomology E M N hf q
example (h : Module.finrank ℂ E < q) : Subsingleton (moduleCohomology N q) :=
  ANNSComparison.subsingleton_cohomology E M N hf h
example (v : bundleDolbeaultCohomology E M N hf 0 q) :
    (bundleDolbeaultZeroCoordinatesEquiv E M N hf hf' e q).symm
      (bundleDolbeaultZeroCoordinatesEquiv E M N hf hf' e q v) = v :=
  (bundleDolbeaultZeroCoordinatesEquiv E M N hf hf' e q).symm_apply_apply v
end Zero

section Quotient
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  (N : SheafOfModules.{0} (holomorphicStructureSheaf E M)) {r : ℕ}
  (hf : HasLocalFrames N r) (p q : ℕ)
example : bundleDolbeaultBoundaries E M N hf p 0 = ⊥ :=
  bundleDolbeaultBoundaries_zero E M N hf p
example (v : bundleDolbeaultCycles E M N hf p q) :
    bundleDolbeaultClass E M N hf p q v = 0 ↔
      v ∈ bundleDolbeaultBoundaries E M N hf p q :=
  bundleDolbeaultClass_eq_zero_iff E M N hf p q v
end Quotient

section General
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [T2Space M] [CompactSpace M] {N : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  {r s n : ℕ} (hf : HasLocalFrames N r) (hf' : HasLocalFrames N s)
  (e : E ≃L[ℂ] (Fin n → ℂ)) (g : HermitianMetric E M) (h : BundleMetric E M N hf)
  (p q : ℕ)
example : bundleDolbeaultCoordinatesEquiv E M N hf hf' e 0 q =
    bundleDolbeaultZeroCoordinatesEquiv E M N hf hf' e q :=
  bundleDolbeaultCoordinatesEquiv_zero E M N hf hf' e q
example (v : bundleDolbeaultCycles E M N hf p q) :
    g.bundleHarmonicDolbeaultEquiv hf h p q
      ((g.bundleHarmonicDolbeaultEquiv hf h p q).symm (bundleDolbeaultClass E M N hf p q v)) =
        bundleDolbeaultClass E M N hf p q v :=
  (g.bundleHarmonicDolbeaultEquiv hf h p q).apply_symm_apply _
example [MeasurableSpace M] [BorelSpace M] : FiniteDimensional ℂ (g.bundleHarmonicForms hf h p q) :=
  (g.bundle_decomposition hf h p q).finiteDimensional
end General

section EmptyFrames
variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [T2Space M] [CompactSpace M] [IsEmpty M]
  (N : SheafOfModules.{0} (holomorphicStructureSheaf E M)) (p q : ℕ)
example : bundleDolbeaultCohomology E M N (r := 0) (fun x ↦ isEmptyElim x) p q ≃ₗ[ℂ]
    bundleDolbeaultCohomology E M N (r := 1) (fun x ↦ isEmptyElim x) p q :=
  (bundleDolbeaultSheafEquiv E M N (r := 0) (fun x ↦ isEmptyElim x) p q).trans
    (bundleDolbeaultSheafEquiv E M N (r := 1) (fun x ↦ isEmptyElim x) p q).symm
end EmptyFrames

end BundleDolbeaultExamples

namespace SerreBundleEvaluationExamples

open SerreDuality HolomorphicModule

section GeneralUniverse
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [T2Space M] [CompactSpace M] (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
  {r q l : ℕ} (hf : HasLocalFrames N r)
  (v v' : bundleDolbeaultCycles E M N hf 0 q)
  (w w' : dualBundleDolbeaultCycles E M N hf (Module.finrank ℂ E) l)
example (hne : q + l ≠ Module.finrank ℂ E) : bundleSerreIntegral E M N hf v w = 0 :=
  bundleSerreIntegral_eq_zero E M N hf hne v w
example (hv : bundleDolbeaultClass E M N hf 0 q v = bundleDolbeaultClass E M N hf 0 q v')
    (hw : dualBundleDolbeaultClass E M N hf (Module.finrank ℂ E) l w =
      dualBundleDolbeaultClass E M N hf (Module.finrank ℂ E) l w') :
    bundleSerreIntegral E M N hf v w = bundleSerreIntegral E M N hf v' w' :=
  bundleSerreIntegral_eq_of_classes E M N hf v v' w w' hv hw
example : dualBundleDolbeaultClass E M N hf (Module.finrank ℂ E) l w = 0 ↔
    w ∈ dualBundleDolbeaultBoundaries E M N hf (Module.finrank ℂ E) l :=
  dualBundleDolbeaultClass_eq_zero_iff E M N hf _ _ w
end GeneralUniverse

section GeneralDegree
variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [T2Space M] [CompactSpace M] (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
  {r q l : ℕ} (hf : HasLocalFrames N r) (h : q + l = Module.finrank ℂ E)
  (v : bundleDolbeaultCycles E M N hf 0 q)
  (w : dualBundleDolbeaultCycles E M N hf (Module.finrank ℂ E) l)
example : bundleSerreIntegral E M N hf v w =
    integralTopForm E M rfl (bundleEvaluationTopForm E M N hf h v w) :=
  bundleSerreIntegral_eq_integralTopForm E M N hf h v w
example : topPairing E M rfl N hf h
    (bundleDolbeaultZeroEquiv E M N hf q (bundleDolbeaultClass E M N hf 0 q v))
    (dualBundleDolbeaultSheafEquiv E M N hf l
      (dualBundleDolbeaultClass E M N hf (Module.finrank ℂ E) l w)) =
    topTrace E M rfl (typedDolbeaultClass E M _ _
      (toTopCycle E M rfl (bundleEvaluationTopForm E M N hf h v w))) :=
  topPairing_bundleDolbeault_eq_topTrace E M N hf h v w
example (z : dualBundleDolbeaultCohomology E M N hf (Module.finrank ℂ E) l) :
    (dualBundleRecoveredEquiv E M N hf l).symm (dualBundleRecoveredEquiv E M N hf l z) = z :=
  (dualBundleRecoveredEquiv E M N hf l).symm_apply_apply z
end GeneralDegree

end SerreBundleEvaluationExamples

namespace BundleSectionsExamples

open Bundle HolomorphicModule TopologicalSpace
open scoped Bundle

section General
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (F : Type) {M : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M]
  (V : M → Type) [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [FiberBundle F V] [VectorBundle ℂ F V]
  {U W : Opens M}

example (s : ∀ x : U, V x.val) (hs : BundleSections.Regular E F V U s) :
    BundleSections.sectionsOn E F V U := ⟨s, (BundleSections.mem_sectionsOn_iff E F V U s).mpr hs⟩
example (h : U ≤ W) (s : onOpen (BundleSections.moduleSheaf E F V) W) (x : U) :
    (BundleSections.onOpenEquiv E F V U (HolomorphicModule.restrict (BundleSections.moduleSheaf E F V) h s)).val x =
      (BundleSections.onOpenEquiv E F V W s).val ⟨x.val, h x.property⟩ :=
  BundleSections.onOpenEquiv_restrict E F V h s x
example (g : HolomorphicFunction E U) (s : onOpen (BundleSections.moduleSheaf E F V) U) (x : U) :
    (BundleSections.onOpenEquiv E F V U (g • s)).val x =
      g x • (BundleSections.onOpenEquiv E F V U s).val x :=
  BundleSections.onOpenEquiv_smul E F V U g s x
example (s : ContMDiffSection 𝓘(ℂ,E) F ∞ V) :
    BundleSections.cohomologyZero E F V ((BundleSections.cohomologyZero E F V).symm s) = s :=
  (BundleSections.cohomologyZero E F V).apply_symm_apply s
example [FiniteDimensional ℂ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ,E)] :
    HasLocalFrames (BundleSections.moduleSheaf E F V) (Module.finrank ℂ F) :=
  BundleSections.hasLocalFrames E F V
example [FiniteDimensional ℂ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ,E)]
    [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M] :
    FiniteDimensional ℂ (moduleCohomology (BundleSections.moduleSheaf E F V) 0) :=
  BundleSections.finiteDimensional_cohomologyZero E F V
example [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ,E)]
    [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M] (q : ℕ) :
    FiniteDimensional ℂ (moduleCohomology (BundleSections.moduleSheaf E F V) q) :=
  ANNSComparison.finiteDimensional_cohomology E M (BundleSections.moduleSheaf E F V)
    (BundleSections.hasLocalFrames E F V) q

example (x : moduleCohomology (BundleSections.moduleSheaf E F V) 0) (p : M) :
    BundleSections.cohomologyZero E F V x p =
      (BundleSections.onOpenEquiv E F V ⊤ (moduleCohomologyZero (BundleSections.moduleSheaf E F V) x)).val
        ⟨p, trivial⟩ := BundleSections.cohomologyZero_apply E F V x p
end General

example : HasLocalFrames
    (BundleSections.moduleSheaf ℂ (Fin 0 → ℂ) (Bundle.Trivial ℂ (Fin 0 → ℂ))) 0 := by
  simpa using BundleSections.hasLocalFrames ℂ (Fin 0 → ℂ) (Bundle.Trivial ℂ (Fin 0 → ℂ))

example : HasLocalFrames
    (BundleSections.moduleSheaf ℂ (Fin 1 → ℂ) (Bundle.Trivial ℂ (Fin 1 → ℂ))) 1 := by
  simpa using BundleSections.hasLocalFrames ℂ (Fin 1 → ℂ) (Bundle.Trivial ℂ (Fin 1 → ℂ))

-- The class represented by the constant unit section evaluates to one.
example : ∃ u : moduleCohomology (BundleSections.moduleSheaf ℂ ℂ (Bundle.Trivial ℂ ℂ)) 0,
    BundleSections.cohomologyZero ℂ ℂ (Bundle.Trivial ℂ ℂ) u (0 : ℂ) = 1 := by
  let s : ContMDiffSection 𝓘(ℂ) ℂ ∞ (Bundle.Trivial ℂ ℂ) := ⟨fun _ ↦ 1, by
    intro x
    apply (contMDiffAt_section_iff x).mpr
    simpa using (contMDiffAt_const : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun _ : ℂ ↦ (1 : ℂ)) x)⟩
  refine ⟨(BundleSections.cohomologyZero ℂ ℂ (Bundle.Trivial ℂ ℂ)).symm s, ?_⟩
  rw [LinearEquiv.apply_symm_apply]
  rfl

end BundleSectionsExamples

section LineBundleSectionComparison

open Bundle TopologicalSpace CategoryTheory Opposite
open scoped Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  (V : M → Type) [TopologicalSpace (TotalSpace ℂ V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [FiberBundle ℂ V] [VectorBundle ℂ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ,E)]

example (s : ContMDiffSection 𝓘(ℂ,E) ℂ ∞ V) (x : M) :
    ((LineCocycle.ofBundle E V).sectionsEquiv (LineCocycle.ofBundleSectionsEquiv E V s)) x =
      LineCocycle.bundleCoord V x (s x) := by
  rw [LineCocycle.sectionsEquiv_apply, LineCocycle.ofBundleSectionsEquiv_apply]

example (s : ContMDiffSection 𝓘(ℂ,E) ℂ ∞ V) (x : M) :
    ((LineCocycle.ofBundle E V).cohomologyZero
      (LineCocycle.ofBundleCohomologyEquiv E V 0
        ((BundleSections.cohomologyZero E ℂ V).symm s))).val x =
      LineCocycle.bundleCoord V x (s x) := by
  rw [LineCocycle.ofBundleCohomologyEquiv_zero_apply, LinearEquiv.apply_symm_apply]

example {ι : Type*} (L : LineCocycle E M ι) (U : Opens M)
    (s : L.sectionsOn U) (x : U) :
    ((L.cocycleSectionsOnEquiv U).symm s).val x = s.val x :=
  L.cocycleSectionsOnEquiv_symm_apply U s x

example {ι : Type*} (L : LineCocycle E M ι) (q : ℕ)
    (x : moduleCohomology (BundleSections.moduleSheaf E ℂ L.bundleCore.Fiber) q) :
    L.cocycleCohomologyEquiv q x = moduleCohomologyMap q L.cocycleModuleIso.hom x := by rfl

end LineBundleSectionComparison

section LineBundleTotalSpaceComparison

open Bundle
open scoped Bundle

universe uTotal vTotal wTotal

variable {E : Type uTotal} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type vTotal} [TopologicalSpace M] [ChartedSpace E M]
  (V : M → Type wTotal) [TopologicalSpace (TotalSpace ℂ V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [FiberBundle ℂ V] [VectorBundle ℂ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ,E)]

example (s : ContMDiffSection 𝓘(ℂ,E) ℂ ∞ V) (x : M) :
    (LineCocycle.ofBundleTotalDiffeomorph E V).symm
      (TotalSpace.mk' ℂ x ((LineCocycle.ofBundle E V).sectionsEquiv
        (LineCocycle.ofBundleSectionsEquiv E V s) x)) = TotalSpace.mk' ℂ x (s x) := by
  rw [← LineCocycle.ofBundleTotalDiffeomorph_section]
  exact (LineCocycle.ofBundleTotalDiffeomorph E V).symm_apply_apply _

example (x : M) (w : (LineCocycle.ofBundle E V).bundleCore.Fiber x) :
    (LineCocycle.ofBundleTotalDiffeomorph E V).symm (TotalSpace.mk' ℂ x w) =
      TotalSpace.mk' ℂ x ((LineCocycle.bundleCoord V x).symm w) :=
  LineCocycle.ofBundleTotalDiffeomorph_symm_apply E V x w

end LineBundleTotalSpaceComparison

section LineBundleOperationsComparison

open Bundle TopologicalSpace CategoryTheory Opposite HolomorphicModule
open scoped Bundle TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  (V W : M → Type)
  [TopologicalSpace (TotalSpace ℂ V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [FiberBundle ℂ V] [VectorBundle ℂ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ,E)]
  [TopologicalSpace (TotalSpace ℂ W)] [∀ x, TopologicalSpace (W x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)] [FiberBundle ℂ W] [VectorBundle ℂ ℂ W]
  [ContMDiffVectorBundle ∞ ℂ W 𝓘(ℂ,E)]

example (U : Opens M) (s : onOpen (BundleSections.moduleSheaf E ℂ V) U)
    (t : onOpen (BundleSections.moduleSheaf E ℂ W) U) (x : U) :
    (((LineCocycle.bundleTensorModuleIso E V W).hom.val.app (op U) (sectionTensor s t)) :
      ((LineCocycle.ofBundle E V).tensor (LineCocycle.ofBundle E W)).sectionsOn U).val x =
        LineCocycle.bundleTensorFiberEquiv E V W x.val
          (((BundleSections.onOpenEquiv E ℂ V U s).val x) ⊗ₜ[ℂ]
            ((BundleSections.onOpenEquiv E ℂ W U t).val x)) :=
  LineCocycle.bundleTensorModuleIso_apply_fiber E V W U s t x

example (U P : Opens M) (h : P ≤ U)
    (a : onOpen (BundleSections.moduleSheaf E ℂ V) P)
    (u : onOpen (moduleDual (BundleSections.moduleSheaf E ℂ V)) U) (x : P) :
    (LineCocycle.bundleDualFiberEquiv E V x.val).symm
        (((LineCocycle.bundleDualModuleIso E V).hom.val.app (op U) u :
          ((LineCocycle.ofBundle E V).homLine (LineCocycle.trivial E M)).sectionsOn U).val
            (Opens.inclusion h x))
      ((BundleSections.onOpenEquiv E ℂ V P a).val x) = dualAt u h a x :=
  LineCocycle.bundleDualModuleIso_apply_fiber E V U P h a u x

section Pullback
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace N] [ChartedSpace F N] (f : ContMDiffMap 𝓘(ℂ,F) 𝓘(ℂ,E) N M ∞)

example (x : N) : (LineCocycle.pullbackAddCommGroup E V f x).toAddCommMonoid =
    (inferInstance : AddCommMonoid ((f *ᵖ V) x)) := by rfl

example (s : ContMDiffSection 𝓘(ℂ,E) ℂ ∞ V) :
    (LineCocycle.ofBundlePullbackIso E V f).sectionsEquiv
      (LineCocycle.ofBundleSectionsEquiv F (f *ᵖ V)
        (LineCocycle.pullbackBundleSections E V f s)) =
    (LineCocycle.ofBundle E V).pullbackSections f.contMDiff (LineCocycle.ofBundleSectionsEquiv E V s) :=
  LineCocycle.ofBundlePullbackIso_sections E V f s
end Pullback

section TensorFiber
variable [∀ x : M, TopologicalSpace
    ((LineCocycle.ofBundle E V).bundleCore.Fiber x ⊗[ℂ]
      (LineCocycle.ofBundle E W).bundleCore.Fiber x)]
  [∀ x : M, IsModuleTopology ℂ
    ((LineCocycle.ofBundle E V).bundleCore.Fiber x ⊗[ℂ]
      (LineCocycle.ofBundle E W).bundleCore.Fiber x)]
example (x : M) (v : V x) (w : W x) :
    ((LineCocycle.ofBundle E V).tensorBundleEquiv (LineCocycle.ofBundle E W) x).symm
      (LineCocycle.bundleCoord V x v ⊗ₜ[ℂ] LineCocycle.bundleCoord W x w) =
        LineCocycle.bundleTensorFiberEquiv E V W x (v ⊗ₜ[ℂ] w) := by
  rw [LineCocycle.tensorBundleEquiv_symm_tmul, LineCocycle.bundleTensorFiberEquiv_tmul]
end TensorFiber

section ConcretePullbacks
local notation "TV" => Bundle.Trivial ℂ ℂ
private def identityCurve : ContMDiffMap 𝓘(ℂ) 𝓘(ℂ) ℂ ℂ ∞ := ⟨id, contMDiff_id⟩
private def constantCurve : ContMDiffMap 𝓘(ℂ) 𝓘(ℂ) ℂ ℂ ∞ := ⟨fun _ ↦ 0, contMDiff_const⟩
example (s : ContMDiffSection 𝓘(ℂ) ℂ ∞ TV) (x : ℂ) :
    LineCocycle.pullbackBundleSections ℂ TV identityCurve s x = s x := by
  rw [LineCocycle.pullbackBundleSections_apply]
  rfl
example (s : ContMDiffSection 𝓘(ℂ) ℂ ∞ TV) (x : ℂ) :
    LineCocycle.pullbackBundleSections ℂ TV constantCurve s x = s 0 := by
  rw [LineCocycle.pullbackBundleSections_apply]
  rfl
end ConcretePullbacks

end LineBundleOperationsComparison

section LocalFrameComparisonExamples

open CategoryTheory TopologicalSpace HolomorphicModule
open scoped Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N P : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {r : ℕ}

example (h : HasLocallyFreeDataOfRank N r) : N.IsLocallyFree :=
  h.hasLocalFrames.isLocallyFree

example (h : HasLocallyFreeDataOfRank N r) (he : Nonempty (N ≅ P)) : HasLocalFrames P r :=
  h.hasLocalFrames.of_iso he

example [IsEmpty X] (r : ℕ) : HasLocallyFreeDataOfRank N r := by
  apply HasLocalFrames.hasLocallyFreeDataOfRank
  intro x
  exact isEmptyElim x

example : HasLocallyFreeDataOfRank
    (BundleSections.moduleSheaf ℂ (Fin 0 → ℂ) (Bundle.Trivial ℂ (Fin 0 → ℂ))) 0 := by
  apply HasLocalFrames.hasLocallyFreeDataOfRank
  simpa using BundleSections.hasLocalFrames ℂ (Fin 0 → ℂ) (Bundle.Trivial ℂ (Fin 0 → ℂ))

example [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
    (h : N.IsFiniteType) (x : X) : FiniteDimensional ℂ (moduleFiber N x) :=
  finiteDimensional_moduleFiber_of_isFiniteType h x

example [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
    (h : HasLocallyFreeDataOfRank N r) : IsCoherent N :=
  h.hasLocalFrames.isCoherent_of_manifold

example [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
    (h : HasLocallyFreeDataOfRank N r) (q : ℕ) :
    FiniteDimensional ℂ (moduleCohomology N q) :=
  ANNSComparison.finiteDimensional_cohomology E X N h.hasLocalFrames q

example [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
    (hl : N.IsLocallyFree) (hf : N.IsFiniteType)
    (hr : ∀ x, Module.finrank ℂ (moduleFiber N x) = r) : HasLocalFrames N r :=
  hasLocalFrames_of_isLocallyFree_of_isFiniteType_of_finrank hl hf hr

example [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [PreconnectedSpace X]
    (hl : N.IsLocallyFree) (hc : IsCoherent N) (x : X) :
    HasLocalFrames N (Module.finrank ℂ (moduleFiber N x)) :=
  hasLocalFrames_of_isLocallyFree_of_isFiniteType_at hl hc.isFiniteType x

example [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [IsEmpty X]
    (r : ℕ) : N.IsLocallyFree ∧ N.IsFiniteType ∧
      ∀ x : X, Module.finrank ℂ (moduleFiber N x) = r := by
  apply hasLocalFrames_iff_locallyFree_finiteType_finrank.mp
  intro x
  exact isEmptyElim x

example [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
    (h : HasLocalFrames N r) : N.IsLocallyFree ∧ N.IsFiniteType ∧
      ∀ x : X, Module.finrank ℂ (moduleFiber N x) = r :=
  hasLocalFrames_iff_locallyFree_finiteType_finrank.mp h

example [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [PreconnectedSpace X]
    (hl : N.IsLocallyFree) (hc : IsCoherent N) (x : X)
    (hr : Module.finrank ℂ (moduleFiber N x) = r) : HasLocalFrames N r :=
  (hasLocalFrames_iff_locallyFree_finiteType_finrank_at x).mpr ⟨hl, hc.isFiniteType, hr⟩

example [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
    (hl : N.IsLocallyFree) (hf : N.IsFiniteType) :
    IsLocallyConstant (fun x : X ↦ Module.finrank ℂ (moduleFiber N x)) :=
  isLocallyConstant_finrank_moduleFiber_of_isLocallyFree_of_isFiniteType hl hf

end LocalFrameComparisonExamples

section SmallManifoldExamples

open scoped TauCeti.ComplexManifold ComplexGeometry.RiemannSphere

universe u v

variable {E : Type u} {X : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

example [FiniteDimensional ℂ E] [SigmaCompactSpace X] : Small.{0} X :=
  small_of_sigmaCompact (E := E) (X := X)

example [FiniteDimensional ℂ E] [SigmaCompactSpace X] :
    SmallManifoldModel E X (Fin (Module.finrank ℂ E) → ℂ) :=
  standardSmallManifoldModel (E := E) (X := X)

example [Small.{0} X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (h : Nonempty (E ≃L[ℂ] F)) : SmallManifoldModel E X F :=
  smallManifoldModelOfEquiv h

example [Small.{0} X] [IsEmpty X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (h : Nonempty (E ≃L[ℂ] F)) : IsEmpty (smallManifoldModelOfEquiv (X := X) h).carrier :=
  (smallManifoldModelOfEquiv (X := X) h).isEmpty

example {F G : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (A : SmallManifoldModel E X F) (B : SmallManifoldModel E X G) (x : A.carrier) :
    B.equiv (A.comparison B x) = A.equiv x :=
  A.comparison_apply B x

example {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : SmallManifoldModel E X F) (B : SmallManifoldModel E X G)
    (C : SmallManifoldModel E X H) :
    (A.comparison B).trans (B.comparison C) = A.comparison C := by
  apply A.comparison_unique C
  intro x
  change C.equiv (B.comparison C (A.comparison B x)) = A.equiv x
  rw [SmallManifoldModel.comparison_apply, SmallManifoldModel.comparison_apply]

example {Z : Type v} [TopologicalSpace Z] [IsEmpty Z] [SigmaCompactSpace Z]
    [ChartedSpace (Fin 0 → ℂ) Z] [IsManifold 𝓘(ℂ, Fin 0 → ℂ) ∞ Z] :
    IsEmpty (smallManifoldModel (E := Fin 0 → ℂ) (X := Z) (F := Fin 0 → ℂ) rfl).carrier :=
  (smallManifoldModel (E := Fin 0 → ℂ) (X := Z) (F := Fin 0 → ℂ) rfl).isEmpty

example (B : Type v) [TopologicalSpace B] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ) ∞ B] [CompactSpace B] [T2Space B] [ConnectedSpace B] :
    firstBettiNumber B = 0 ↔ Nonempty (B ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ RiemannSphere) :=
  firstBettiNumber_eq_zero_iff_sphere (B := B)

end SmallManifoldExamples

section CartierSectionComparison

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  (L : LineCocycle E M ι) (A : LineCocycle E M κ)
  (s : L.sections) (t : A.sections) (hs : Dense {x | s.val x ≠ 0})

example : ∃! e : L.Iso (CartierEquations.ofSection L s hs).line,
    e.sectionsEquiv s = (CartierEquations.ofSection L s hs).canonicalSection :=
  CartierEquations.existsUnique_ofSection_iso L s hs

example (v : L.sections) (x : M) :
    ((CartierEquations.ofSectionIso L s hs).sectionsEquiv v).val x = v.val x := by
  rw [LineCocycle.Iso.sectionsEquiv_apply, CartierEquations.ofSectionIso_apply, one_mul]

example : (∃! e : L.Iso A, e.sectionsEquiv s = t) ↔
    ∀ x, ∃ i j, x ∈ L.domain i ∧ x ∈ A.domain j ∧
      LocallyAssociatedAt E (L.coeff s.val i) (A.coeff t.val j) x :=
  LineCocycle.existsUnique_iso_iff_locallyAssociated hs

example (D : CartierEquations E M ι) {i : ι} {x : M} (hx : x ∈ D.domain i) :
    (CartierEquations.ofSection D.line D.canonicalSection D.dense_ne_zero).equation i x =
      D.equation i x :=
  CartierEquations.ofSection_canonicalSection_equation D hx

example [IsEmpty M] : ∃! e : L.Iso A, e.sectionsEquiv s = t := by
  have hd : Dense {x | s.val x ≠ 0} := by
    intro x
    exact isEmptyElim x
  apply (LineCocycle.existsUnique_iso_iff_locallyAssociated hd).2
  intro x
  exact isEmptyElim x

end CartierSectionComparison

section CartierSmoothComparison

variable {F E M ι : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {S : Set M} (h : IsSmoothHypersurface F E S) {L : LineCocycle E M ι}
  {s : L.sections} (hs : LineCocycle.IsDefiningSection s S)

example : ∃! e : h.line.Iso L, e.sectionsEquiv h.canonicalSection = s :=
  h.existsUnique_iso hs

end CartierSmoothComparison

section CurveDivisorDenseExamples

open CurveDivisor LineCocycle
open scoped Topology

variable {B ι κ : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  (L : LineCocycle ℂ B ι) (K : LineCocycle ℂ B κ)
  (s : L.sections) (t : K.sections) (hs : Dense {x | s.val x ≠ 0})
  (ht : Dense {x | t.val x ≠ 0})

example : (L.tensor K).zeroDivisorOfDense (L.tensorSections K s t)
      (dense_nonzero_tensorSections hs ht) = L.zeroDivisorOfDense s hs + K.zeroDivisorOfDense t ht :=
  zeroDivisorOfDense_tensorSections hs ht

example : ∃! e : (line (L.zeroDivisorOfDense s hs)).Iso L,
    e.sectionsEquiv (canonicalSection _ (L.zeroDivisorOfDense_nonneg hs)) = s :=
  existsUnique_iso_zeroDivisorOfDense hs

example [PreconnectedSpace B] (h : s ≠ 0) :
    L.zeroDivisorOfDense s hs = L.zeroDivisor s h := by rfl

example [ConnectedSpace B] (h : s ≠ 0) :
    ∃ e : (line (L.zeroDivisor s h)).Iso L,
      e.sectionsEquiv (canonicalSection _ (L.zeroDivisor_nonneg h)) = s :=
  (existsUnique_iso_zeroDivisorOfDense (L.dense_nonzero h)).exists

example [IsEmpty B] :
    L.zeroDivisorOfDense s (by intro b; exact isEmptyElim b) = 0 := by
  ext b
  exact isEmptyElim b

example (D : CartierEquations ℂ B ι) :
    0 ≤ D.line.zeroDivisorOfDense D.canonicalSection D.dense_ne_zero :=
  D.line.zeroDivisorOfDense_nonneg D.dense_ne_zero

example (D D' : Function.locallyFinsupp B ℤ) (hD : 0 ≤ D) (hD' : 0 ≤ D') :
    (tensorIso D D').sectionsEquiv ((line D).tensorSections (line D')
      (canonicalSection D hD) (canonicalSection D' hD')) =
      canonicalSection (D + D') (add_nonneg hD hD') :=
  tensorIso_canonicalSections D D' hD hD'

example : (line (0 : Function.locallyFinsupp B ℤ)).zeroDivisorOfDense
      (canonicalSection 0 (le_refl 0)) (canonicalSection_dense_ne_zero 0 (le_refl 0)) = 0 :=
  zeroDivisorOfDense_canonicalSection 0 (le_refl 0)

example (b : B) :
    let D := point b + point b
    let hD : 0 ≤ D := add_nonneg (point_nonneg b) (point_nonneg b)
    (line D).zeroDivisorOfDense (canonicalSection D hD) (canonicalSection_dense_ne_zero D hD) b = 2 := by
  intro D hD
  rw [zeroDivisorOfDense_canonicalSection]
  simp [D, point]

end CurveDivisorDenseExamples

section DisconnectedCurveDivisorExample

open CurveDivisor

example :
    (line (0 : Function.locallyFinsupp (ℂ ⊕ ℂ) ℤ)).zeroDivisorOfDense
      (canonicalSection 0 (le_refl 0)) (canonicalSection_dense_ne_zero 0 (le_refl 0)) = 0 :=
  zeroDivisorOfDense_canonicalSection 0 (le_refl 0)

open Filter
open scoped Topology

-- A nonzero section can vanish identically on one component.
example : ∃ s : (LineCocycle.trivial ℂ (ℂ ⊕ ℂ)).sections,
    s ≠ 0 ∧ (LineCocycle.trivial ℂ (ℂ ⊕ ℂ)).vanishingOrder s (Sum.inl 0) = ⊤ := by
  let s : (LineCocycle.trivial ℂ (ℂ ⊕ ℂ)).sections :=
    ⟨Sum.elim (fun _ ↦ 0) (fun _ ↦ 1),
     LineCocycle.mem_trivial_sections_iff.mpr (contMDiff_const.sumElim contMDiff_const)⟩
  refine ⟨s, ?_, (LineCocycle.vanishingOrder_eq_top _ s).mpr ?_⟩
  · intro hs
    have h : (1 : ℂ) = 0 := congrArg (fun a : (LineCocycle.trivial ℂ (ℂ ⊕ ℂ)).sections ↦
      a.val (Sum.inr 0)) hs
    exact one_ne_zero h
  · have h : Set.range (Sum.inl : ℂ → ℂ ⊕ ℂ) ∈ 𝓝 (Sum.inl 0) :=
      isOpen_range_inl.mem_nhds ⟨0, rfl⟩
    filter_upwards [h] with z hz
    obtain ⟨x, rfl⟩ := hz
    rfl

end DisconnectedCurveDivisorExample

section CurveDivisorWeilExamples

open CurveDivisor
open TauCeti.AlgebraicGeometry

variable {B : Type*} [TopologicalSpace B] [CompactSpace B]
  (D D' : Function.locallyFinsupp B ℤ) (A : WeilDivisor B)

example : toWeil.symm (toWeil D) = D := toWeil.symm_apply_apply D
example : toWeil (toWeil.symm A) = A := toWeil.apply_symm_apply A
example : toWeil (D + D') = toWeil D + toWeil D' := map_add toWeil D D'
example : 0 ≤ toWeil D ↔ 0 ≤ D := by
  simpa only [map_zero] using (toWeil_le_iff (0 : Function.locallyFinsupp B ℤ) D)
example : 0 ≤ toWeil.symm A ↔ 0 ≤ A := by
  simpa only [map_zero, toWeil.apply_symm_apply] using
    (toWeil_le_iff (0 : Function.locallyFinsupp B ℤ) (toWeil.symm A)).symm
example : WeilDivisor.degree (toWeil D) = CurveDivisor.degree D := degree_toWeil D

end CurveDivisorWeilExamples

section CurveDivisorMeromorphicExamples

open CurveDivisor LineCocycle TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped Topology

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] (D : Function.locallyFinsupp B ℤ) (U V : Opens B)

example (s : (line D).sectionsOn U) (x : U) (hx : D x.val = 0) :
    (divisorSectionsEquiv D U s).val x = s.val x := divisorSectionsEquiv_apply D U s x hx

example (h : V ≤ U) (s : (line D).sectionsOn U) :
    (divisorSectionsEquiv D V ((line D).restrictSections h s)).val =
      (divisorSectionsEquiv D U s).val ∘ Opens.inclusion h :=
  divisorSectionsEquiv_restrict D U h s

example [ConnectedSpace B] (A : WeilDivisor B) :
    (line (toWeil.symm A)).degree = WeilDivisor.degree A := by
  have h := degree_toWeil (toWeil.symm A)
  exact (LineCocycle.degree_divisor (toWeil.symm A)).trans (by simpa using h.symm)

end CurveDivisorMeromorphicExamples

section SphereRiemannRoch
open CurveDivisor Module
open scoped RiemannSphere

example (p : RiemannSphere) :
    (finrank ℂ (line (point p + point p)).sections : ℤ) -
      finrank ℂ ((line (point p + point p)).cohomology 1) = 3 := by
  have hg : curveGenus RiemannSphere = 0 :=
    (curveGenus_eq_zero_iff_sphere RiemannSphere).mpr ⟨Diffeomorph.refl _ _ _⟩
  rw [LineCocycle.riemannRoch, LineCocycle.degree_divisor, map_add, degree_point, hg]
  norm_num
end SphereRiemannRoch

section OneFormComparisons

open ComplexGeometry CategoryTheory Opposite TopologicalSpace Module
open scoped ContDiff Manifold

example {E : Type 1} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : E →L[ℂ] ℂ) (v : Fin 1 → E) :
    HolomorphicForm.covectorEquiv E α v = α (v 0) :=
  HolomorphicForm.covectorEquiv_apply α v

section OneForms
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (U V : Opens X) (h : U ≤ V)
  (s : HolomorphicDeRham.sections E V) (t : HolomorphicForm.sections E 1 U)
  (g : HolomorphicFunction E V) (x : U) (v : E)

example : (HolomorphicForm.oneSectionsEquiv V).symm
    (HolomorphicForm.oneSectionsEquiv V s) = s := (HolomorphicForm.oneSectionsEquiv V).symm_apply_apply s
example : HolomorphicForm.oneSectionsEquiv U ((HolomorphicForm.oneSectionsEquiv U).symm t) = t :=
  (HolomorphicForm.oneSectionsEquiv U).apply_symm_apply t
example : (HolomorphicForm.oneSectionsEquiv U
    (HolomorphicDeRham.restrict h s)).val x (fun _ ↦ v) = s.val ⟨x.val, h x.property⟩ v :=
  HolomorphicForm.oneSectionsEquiv_apply U _ x _
example : ((HolomorphicForm.oneSectionsEquiv U).symm t).val x v = t.val x (fun _ ↦ v) :=
  HolomorphicForm.oneSectionsEquiv_symm_apply U t x v
example : HolomorphicForm.oneSectionsEquiv U (HolomorphicDeRham.restrict h s) =
    HolomorphicForm.restrict h (HolomorphicForm.oneSectionsEquiv V s) := by rfl
example : HolomorphicForm.oneSectionsEquiv V (g • s) = g • HolomorphicForm.oneSectionsEquiv V s :=
  (HolomorphicForm.oneSectionsEquiv V).map_smul g s
example : (HolomorphicForm.oneIso E X).hom.val.app (op V) s =
    HolomorphicForm.oneSectionsEquiv V s := HolomorphicForm.oneIso_hom_app V s
example : (HolomorphicForm.oneIso E X).inv.val.app (op U) t =
    (HolomorphicForm.oneSectionsEquiv U).symm t := HolomorphicForm.oneIso_inv_app U t
example (f : HolomorphicFunction E U) :
    HolomorphicForm.derivative (HolomorphicForm.zeroSectionsEquiv U f) =
      HolomorphicForm.oneSectionsEquiv U (HolomorphicDeRham.gradient f) :=
  HolomorphicForm.derivative_zeroSections f
example [FiniteDimensional ℂ E] (e : Basis (Fin 2) ℂ E) :
    HolomorphicForm.topSectionsEquiv e V (HolomorphicForm.derivative (HolomorphicForm.oneSectionsEquiv V s)) =
      HolomorphicDeRham.exteriorSection e s := HolomorphicForm.derivative_oneSections e s
end OneForms

end OneFormComparisons

section CanonicalRepresentationExamples

open ComplexGeometry CategoryTheory Opposite TopologicalSpace Module
open scoped ContDiff Manifold

section OpenInLargeUniverse
variable {X : Type 1} [TopologicalSpace X] (E : Type*) [NormedAddCommGroup E]
  [NormedSpace ℂ E] [ChartedSpace E X] (U : Opens X) (V : Opens U)
example (x : V) : (HolomorphicOpen.upEquiv E U V x).val = x.val.val :=
  HolomorphicOpen.upEquiv_apply E U V x
example (x : HolomorphicOpen.ambientOpen U V) :
    ((HolomorphicOpen.upEquiv E U V).symm x).val.val = x.val :=
  HolomorphicOpen.upEquiv_symm_apply E U V x
end OpenInLargeUniverse

section CanonicalPower
variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  (U : Opens X) (V : Opens U) (m : ℤ)
example (s : ((canonicalLine E X).power m).sectionsOn U) (x : U) :
    ((canonicalLineModuleIso E X m).hom.val.app (op U) s : canonicalPower E U m).val x = s.val x :=
  canonicalLineModuleIso_hom_app E X m U s x
example (s : ((canonicalLine E X).power (0 : ℤ)).sectionsOn U) (x : U) :
    ((canonicalLineModuleIso E X 0).hom.val.app (op U) s : canonicalPower E U 0).val x = s.val x :=
  canonicalLineModuleIso_hom_app E X 0 U s x
example (s : ((canonicalLine E X).power (-1 : ℤ)).sectionsOn U) (x : U) :
    ((canonicalLineModuleIso E X (-1)).hom.val.app (op U) s : canonicalPower E U (-1)).val x = s.val x :=
  canonicalLineModuleIso_hom_app E X (-1) U s x
example (s : (canonicalLine E X).sectionsOn (HolomorphicOpen.ambientOpen U V)) (x : V) :
    ((HolomorphicOpen.canonicalIso E U).hom.val.app (op V) s : (canonicalLine E U).sectionsOn V).val x =
      s.val (HolomorphicOpen.upEquiv E U V x) := HolomorphicOpen.canonicalIso_hom_apply E U V s x
example (s : (canonicalLine E U).sectionsOn V) (x : HolomorphicOpen.ambientOpen U V) :
    ((HolomorphicOpen.canonicalIso E U).inv.val.app (op V) s :
      (canonicalLine E X).sectionsOn (HolomorphicOpen.ambientOpen U V)).val x =
      s.val ((HolomorphicOpen.upEquiv E U V).symm x) := HolomorphicOpen.canonicalIso_inv_apply E U V s x
example (s : ((canonicalLine E X).power m).sectionsOn U) (x : U) :
    (canonicalLineEquivOn E X m U s).val x = s.val x := by simp
example (s : canonicalPower E U (-1)) (x : U) :
    ((canonicalLineEquivOn E X (-1) U).symm s).val x = s.val x := by simp
example {f : X → Y} (hf : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ f)
    (s : ((canonicalLine E Y).pullback hf.contMDiff).sections) (x : X) :
    ((jacobianIso hf).sectionsEquiv s).val x = mapJacobian E f x (f x) x * s.val x := by
  rw [LineCocycle.Iso.sectionsEquiv_apply, jacobianIso_apply]
example {f : X → Y} (hf : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ f)
    (s : canonicalPower E Y (-1)) :
    ((jacobianPowerIso hf (-1)).sectionsEquiv
      (((canonicalLine E Y).power (-1)).pullbackSections hf.contMDiff s)).val =
        powerPullback E f (-1) s.val := jacobianPowerIso_pullbackSections hf (-1) s
end CanonicalPower

section Coefficients
open HolomorphicForm HolomorphicModule
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {n : ℕ} (e : Basis (Fin n) ℂ E) {ι : Type*} (L : LineCocycle E X ι)
  (U W : Opens X) (h : W ≤ U) (w : sections E n U) (b : L.sectionsOn U) (y : U)
example : ((coefficientLineIso e L).hom.val.app (op U) (formTensor (N := L.moduleSheaf) w b) :
      ((canonicalLine E X).tensor L).sectionsOn U).val y = w.val y e * b.val y :=
  coefficientLineIso_formTensor e L w b y
example : HolomorphicModule.restrict (coefficientSheaf n L.moduleSheaf) h (formTensor w b) =
    formTensor (HolomorphicForm.restrict h w) (HolomorphicModule.restrict L.moduleSheaf h b) :=
  restrict_formTensor (N := L.moduleSheaf) h w b
end Coefficients

section PreviousOpenNotation
variable {X : Type} [TopologicalSpace X] (U : Opens X) (V : Opens U)
example : HolomorphicOpen.ambientOpen U V = Oka.Stein.Open.up U V := rfl
end PreviousOpenNotation

section BasisChange
open HolomorphicForm
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {n : ℕ} (e e' : Basis (Fin n) ℂ E) (q : ℕ)
  (z : moduleCohomology (moduleSheaf E X n) q)
example : (topIso X e').hom =
    (topIso X e).hom ≫ scalarEnd (canonicalLine E X).moduleSheaf (e.det e') := topIso_hom_change e e'
example : moduleCohomologyMap q (topIso X e').hom z =
    (e.det e') • moduleCohomologyMap q (topIso X e).hom z := topIso_cohomology_change e e' q z
end BasisChange

section OpenJacobian
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (U : Opens X) (s : (canonicalLine E X).sectionsOn U)
example : (jacobianIso (isLocalDiffeomorph_subtypeVal (𝕜 := ℂ) (E := E) U)).sectionsEquiv s =
    canonicalOpenEquiv E U s := jacobianIso_subtypeVal_sectionsEquiv U s
end OpenJacobian

end CanonicalRepresentationExamples

section CanonicalCoordinateComparison

open ComplexGeometry ComplexGeometry.HolomorphicForm ComplexGeometry.ANNSComparison
open ComplexGeometry.SerreDuality Module
open scoped ContDiff Manifold
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] {n : ℕ} (a a' : E ≃L[ℂ] (Fin n → ℂ))
example : (coordinateBasis a).det (coordinateBasis a') =
    LinearMap.det (a.toContinuousLinearMap ∘L a'.symm.toContinuousLinearMap).toLinearMap := by
  exact coordinateBases_det a a'
example (x : moduleCohomology (moduleSheaf E X n) n) :
    canonicalTrace E X a (moduleCohomologyMap n (topIso X (coordinateBasis a)).hom x) =
      canonicalTrace E X a' (moduleCohomologyMap n (topIso X (coordinateBasis a')).hom x) := by
  rw [← topTrace_eq_canonicalTrace E X a x, ← topTrace_eq_canonicalTrace E X a' x]

end CanonicalCoordinateComparison

section CanonicalCoordinateScaling

open ComplexGeometry ComplexGeometry.HolomorphicForm ComplexGeometry.ANNSComparison Module
open scoped ContDiff Manifold

private noncomputable def coordOne : ℂ ≃L[ℂ] (Fin 1 → ℂ) :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm

private noncomputable def coordDouble : ℂ ≃L[ℂ] (Fin 1 → ℂ) :=
  (LinearEquiv.smulOfNeZero ℂ ℂ (2 : ℂ) (by norm_num)).toContinuousLinearEquiv.trans coordOne

example : (coordinateBasis coordOne).det (coordinateBasis coordDouble) = (1 / 2 : ℂ) := by
  change ((Pi.basisFun ℂ (Fin 1)).map coordOne.symm.toLinearEquiv).det
    ((Pi.basisFun ℂ (Fin 1)).map coordDouble.symm.toLinearEquiv) = _
  rw [coordinateBases_det]
  have h : (coordOne.toContinuousLinearMap ∘L coordDouble.symm.toContinuousLinearMap).toLinearMap =
      (1 / 2 : ℂ) • (LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) := by
    ext v i
    fin_cases i
    simp [coordOne, coordDouble, LinearEquiv.smulOfNeZero, LinearEquiv.smulOfUnit, DistribMulAction.toLinearEquiv, Units.smul_def]
  rw [h, LinearMap.det_smul, LinearMap.det_id, mul_one]
  norm_num

open ComplexGeometry.SerreDuality
variable (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
example (y : (canonicalLine ℂ X).cohomology 1) :
    canonicalTrace ℂ X coordDouble y = 2 * canonicalTrace ℂ X coordOne y := by
  rw [canonicalTrace_eq_serreTrace coordDouble, canonicalTrace_eq_serreTrace coordOne]
  simp [coordDouble, coordOne, LinearEquiv.smulOfNeZero, LinearEquiv.smulOfUnit,
    DistribMulAction.toLinearEquiv, Units.smul_def]
  ring

end CanonicalCoordinateScaling

namespace PositiveLineExamples

open ComplexGeometry.SurfaceAnalysis.Curvature TopologicalSpace Bundle
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] [T2Space X]
  {ι : Type*} {L : LineCocycle E X ι} (a : Weight L)

-- The group `H¹(X, K ⊗ V)` vanishes for a positive Mathlib line bundle `V`. No Kähler metric is given.
example (V : X → Type) [TopologicalSpace (TotalSpace ℂ V)] [∀ x, TopologicalSpace (V x)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [FiberBundle ℂ V] [VectorBundle ℂ ℂ V]
    [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] (a : Weight (LineCocycle.ofBundle E V))
    (ha : a.IsPositive) (x : ((canonicalLine E X).tensor (LineCocycle.ofBundle E V)).cohomology 1) :
    x = 0 :=
  have := kodaira_vanishing a ha one_pos
  Subsingleton.elim x 0

-- In dimension zero every metric is positive.
example [Subsingleton E] : a.IsPositive := fun _ v hv ↦ (hv (Subsingleton.elim v 0)).elim

-- Forms of type `(0, q)` are not covered unless `q > n`.
example (ha : a.IsPositive) {q : ℕ} (hq : Module.finrank ℂ E < q) :
    Subsingleton (moduleCohomology (HolomorphicForm.coefficientSheaf 0 L.moduleSheaf) q) :=
  nakano_vanishing a ha (by omega)

-- On harmonic forms the Laplacian of `∂_h` is minus the curvature operator.
example (g : HermitianMetric E X) (hg : g.IsKahler) (h : BundleMetric E X L.moduleSheaf L.hasLocalFrames)
    (p q : ℕ) (v : bundleForms E X L.moduleSheaf L.hasLocalFrames p q)
    (hv : v ∈ g.bundleHarmonicForms L.hasLocalFrames h p q) :
    g.bundleDelLaplacian L.hasLocalFrames h p q v =
      -g.bundleCurvatureOperator L.hasLocalFrames h p q v := by
  have hz : g.bundleLaplacian L.hasLocalFrames h p q v = 0 :=
    (g.mem_bundleHarmonicForms_iff _ h p q v).mp hv
  have hs := LinearMap.congr_fun (g.bochner_kodaira_nakano L.hasLocalFrames h p q hg) v
  exact eq_neg_of_add_eq_zero_left (hs.symm.trans hz)

-- The curvature operator vanishes for `p + q = n`.
example (g : HermitianMetric E X) (hg : g.fundamentalForm = a.form) {p q : ℕ}
    (hpq : p + q = Module.finrank ℂ E) :
    g.bundleCurvatureOperator L.hasLocalFrames a.bundleMetric p q = 0 := by
  have h : (p : ℂ) + q - Module.finrank ℂ E = 0 := by
    rw [← hpq]
    push_cast
    exact sub_self _
  rw [g.bundleCurvatureOperator_eq_smul a hg, h, zero_smul]

end PositiveLineExamples

namespace SpherePositivityExamples
open RiemannSphere CurveDivisor
open scoped RiemannSphere

private abbrev K := canonicalLine ℂ RiemannSphere

private theorem genus_sphere : curveGenus RiemannSphere = 0 :=
  (curveGenus_eq_zero_iff_sphere RiemannSphere).mpr ⟨Diffeomorph.refl _ _ _⟩

/-- The dimension of `H¹` on the sphere from Riemann–Roch, without the vanishing theorem. -/
private theorem finrank_cohomology_one {ι : Type*} (L : LineCocycle ℂ RiemannSphere ι) :
    (finrank ℂ (L.cohomology 1) : ℤ) = (L.degree + 1).toNat - (L.degree + 1) := by
  have h := L.riemannRoch
  rw [genus_sphere, finrank_eq_degree_add_one] at h
  push_cast at h
  linarith

private theorem degree_twist {ι : Type*} (L : LineCocycle ℂ RiemannSphere ι) :
    (K.tensor L).degree = L.degree - 2 := by
  rw [LineCocycle.degree_tensor, degree_canonicalLine]
  ring

-- Kodaira vanishing for the line bundle of degree one.
example : Subsingleton ((K.tensor hyperplane).cohomology 1) :=
  kodaira_vanishing hyperplaneWeight isPositive_hyperplaneWeight one_pos

-- Riemann–Roch gives the same dimension: `K ⊗ O(1)` has degree `-1` and `h¹ = 0`.
example : (K.tensor hyperplane).degree = -1 ∧ finrank ℂ ((K.tensor hyperplane).cohomology 1) = 0 := by
  have hd : (K.tensor hyperplane).degree = -1 := by rw [degree_twist, degree_hyperplane]; norm_num
  refine ⟨hd, ?_⟩
  have h := finrank_cohomology_one (K.tensor hyperplane)
  rw [hd] at h
  norm_num at h
  exact h

-- For the dual line bundle `K ⊗ O(-1)` has degree `-3` and `h¹ = 2`.
private theorem finrank_dual_twist :
    finrank ℂ ((K.tensor (hyperplane.power (-1))).cohomology 1) = 2 := by
  have hd : (K.tensor (hyperplane.power (-1))).degree = -3 := by
    rw [degree_twist, LineCocycle.degree_power, degree_hyperplane]
    norm_num
  have h := finrank_cohomology_one (K.tensor (hyperplane.power (-1)))
  rw [hd] at h
  norm_num at h
  exact_mod_cast h

-- Hence the dual line bundle has no positive metric.
example (a : SurfaceAnalysis.Curvature.Weight (hyperplane.power (-1))) : ¬a.IsPositive := by
  intro ha
  have := kodaira_vanishing a ha one_pos
  have h := finrank_dual_twist
  rw [finrank_zero_of_subsingleton] at h
  norm_num at h

-- Nakano vanishing for one-forms with values in the same line bundle.
example : Subsingleton
    (moduleCohomology (HolomorphicForm.coefficientSheaf 1 hyperplane.moduleSheaf) 1) :=
  nakano_vanishing hyperplaneWeight isPositive_hyperplaneWeight (by simp)

-- At the origin the curvature form is `i dz ∧ dz̄`, with value `2` on the pair `(1, i)`.
example : hyperplaneWeight.form.val (↑(0 : ℂ) : RiemannSphere) ![(1 : ℂ), Complex.I] = 2 := by
  rw [hyperplaneWeight_form_apply]
  simp

-- On the sphere the curvature operator is the identity in type `(1, 1)` and minus the identity in
-- type `(0, 0)`.
example (v : bundleForms ℂ RiemannSphere hyperplane.moduleSheaf hyperplane.hasLocalFrames 1 1) :
    bundleWedge hyperplane.hasLocalFrames hyperplaneWeight.curvatureForm 0 0
        (fubiniStudyMetric.bundleLefschetzAdjoint hyperplane.hasLocalFrames 0 0 v) -
      fubiniStudyMetric.bundleLefschetzAdjoint hyperplane.hasLocalFrames 1 1
        (bundleWedge hyperplane.hasLocalFrames hyperplaneWeight.curvatureForm 1 1 v) = v := by
  rw [← fubiniStudyMetric.bundleCurvatureOperator_apply hyperplaneWeight v,
    fubiniStudyMetric.bundleCurvatureOperator_eq_smul hyperplaneWeight
      fundamentalForm_fubiniStudyMetric]
  simp

example (v : bundleForms ℂ RiemannSphere hyperplane.moduleSheaf hyperplane.hasLocalFrames 0 0) :
    fubiniStudyMetric.bundleLefschetzAdjoint hyperplane.hasLocalFrames 0 0
      (bundleWedge hyperplane.hasLocalFrames hyperplaneWeight.curvatureForm 0 0 v) = v := by
  have h := fubiniStudyMetric.bundleCurvatureOperator_apply_of_eq_zero hyperplaneWeight (.inl rfl) v
  rw [fubiniStudyMetric.bundleCurvatureOperator_eq_smul hyperplaneWeight
    fundamentalForm_fubiniStudyMetric] at h
  simpa using h.symm

-- The square of the norm of a section of `O(1)` is `|c|² / (1 + |z|²)`.
example (v w : bundleForms ℂ RiemannSphere hyperplane.moduleSheaf hyperplane.hasLocalFrames 0 0)
    (x : RiemannSphere) (t : Fin (0 + 0) → ℂ) :
    fubiniStudyMetric.bundlePointwiseInner hyperplane.hasLocalFrames hyperplaneWeight.bundleMetric v w x =
      ((1 + ‖chartAt ℂ x x‖ ^ 2)⁻¹ : ℝ) *
        (hyperplane.formValue x v t * starRingEnd ℂ (hyperplane.formValue x w t)) := by
  obtain ⟨b, hb⟩ := fubiniStudyMetric.exists_orthonormal x
  have hu : Real.exp (2 * hyperplaneWeight.u (hyperplane.indexAt x) x) =
      (1 + ‖chartAt ℂ x x‖ ^ 2)⁻¹ := by
    rw [show hyperplane.indexAt x = x from rfl, hyperplaneWeight_u,
      show 2 * (-(1 / 2) * Real.log (1 + ‖chartAt ℂ x x‖ ^ 2)) =
        -Real.log (1 + ‖chartAt ℂ x x‖ ^ 2) by ring, Real.exp_neg, Real.exp_log (by positivity)]
  have : IsEmpty (Fin (0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))
  have hJ : Unique (Fin (0 + 0) ↪o Fin (finrank ℂ ℂ * 2)) :=
    ⟨⟨OrderEmbedding.ofIsEmpty⟩, fun _ ↦ RelEmbedding.ext fun i ↦ isEmptyElim i⟩
  rw [hyperplaneWeight.bundlePointwiseInner_bundleMetric fubiniStudyMetric v w x b hb, hu,
    Fintype.sum_unique, Subsingleton.elim (b ∘ _) t]

end SpherePositivityExamples

namespace TrivialLineExamples
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

-- Harmonic forms with values in the trivial line bundle have the dimension of the scalar ones.
example (g : HermitianMetric E X) (p q : ℕ) :
    finrank ℂ (g.bundleHarmonicForms _ (trivialWeight E X).bundleMetric p q) =
      finrank ℂ (g.harmonicForms p q) := by
  rw [← g.map_bundleHarmonicForms_trivialWeight]
  exact ((trivialFormEquiv E X p q).submoduleMap _).finrank_eq

end TrivialLineExamples

end ComplexGeometry.Tests
