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
  isConnected_fibre_of_covering_of_product a.isCoveringMap_componentBase convex_univ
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
    fibreJacobian (LinearEquiv.refl ℂ Plane) (incl c) Prod.snd x = 1 := by
  rw [fibreJacobian_eq_of_lift _ (incl_holo c) proj_holo (b := c) (fun _ ↦ rfl)
    (incl_inj c) (fun _ ↦ proj_surj _) x (w := LinearMap.inr ℂ ℂ ℂ) (by rw [proj_deriv]; rfl),
    incl_deriv]
  have hi : (LinearEquiv.refl ℂ Plane).toLinearMap.comp
      ((LinearMap.inl ℂ ℂ ℂ).coprod (LinearMap.inr ℂ ℂ ℂ)) = LinearMap.id := by
    ext <;> simp
  rw [hi, LinearMap.det_id]

example (m : ℤ) (s : canonicalPower Plane Plane m) (c x : ℂ) :
    (restrictToFibre (LinearEquiv.refl ℂ Plane) (incl_holo c) proj_holo (b := c)
      (fun _ ↦ rfl) (incl_inj c) (fun _ ↦ proj_surj _) m s).val x = s.val (x, c) := by
  rw [restrictToFibre_apply, slice_det, one_zpow, one_mul]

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
    fibreJacobian (LinearEquiv.refl ℂ Plane) (incl c) doubleProj x = (2 : ℂ)⁻¹ := by
  let w := (2 : ℂ)⁻¹ • LinearMap.inr ℂ ℂ ℂ
  have hw : (modelDifferential Plane ℂ doubleProj (incl c x)).comp w = LinearMap.id := by
    rw [double_deriv]
    apply LinearMap.ext
    intro t
    simp [w]
  rw [fibreJacobian_eq_of_lift _ (incl_holo c) doubleProj.contDiff.contMDiff
    (b := 2 * c) (fun _ ↦ rfl) (incl_inj c) (fun _ ↦ double_surj _) x hw, incl_deriv]
  have hi : (LinearEquiv.refl ℂ Plane).toLinearMap.comp
      ((LinearMap.inl ℂ ℂ ℂ).coprod w) =
      (LinearMap.id : ℂ →ₗ[ℂ] ℂ).prodMap ((2 : ℂ)⁻¹ • LinearMap.id) := by
    apply LinearMap.ext
    intro ⟨z,t⟩
    simp [w]
  rw [hi, LinearMap.det_prodMap, LinearMap.det_smul]
  simp

-- The component was chosen on the whole plane before selecting the fibre.
abbrev sliceRoots (c : ℂ) :=
  CanonicalRoot.FibreRoot (LinearEquiv.refl ℂ Plane) (incl_holo c) proj_holo (b := c)
    (fun _ ↦ rfl) (incl_inj c) (fun _ ↦ proj_surj _) (frame 12) (by decide) (frame_ne_zero 12)

example (a : Roots 12 (by decide)) (c : ℂ) :
    ∃ z : sliceRoots c, z.componentGroup = a.componentGroup ∧
      Nonempty (z.component ≃ₜ ↥(a.componentBase ⁻¹' range (incl c))) := by
  have hcon : IsPreconnected (a.componentBase ⁻¹' range (incl c)) := by
    have ht : IsConnected ((parameter ∘ a.componentBase) ⁻¹' {⟨c, mem_univ _⟩}) :=
      isConnected_fibre_of_covering_of_product a.isCoveringMap_componentBase convex_univ
        ((Homeomorph.refl ℂ).prodCongr (Homeomorph.Set.univ ℂ).symm) (fun _ ↦ rfl) _
    have hr : range (incl c) = parameter ⁻¹' {⟨c, mem_univ _⟩} := by
      ext x
      exact ⟨by rintro ⟨y, rfl⟩; exact rfl,
        fun h ↦ ⟨x.1, Prod.ext rfl (congrArg Subtype.val
          (show parameter x = ⟨c, mem_univ _⟩ from h)).symm⟩⟩
    rw [hr]
    exact ht.isPreconnected
  obtain ⟨z, hz, _⟩ := CanonicalRoot.exists_fromFibre_mem_component (LinearEquiv.refl ℂ Plane)
    (incl_holo c) proj_holo (b := c) (fun _ ↦ rfl) (incl_inj c) (fun _ ↦ proj_surj _) a 0
  have he : Topology.IsEmbedding (incl c) := isEmbedding_prodMkLeft _
  exact ⟨z, CanonicalRoot.componentGroup_fromFibre _ _ _ _ _ _ a z he hz hcon,
    ⟨CanonicalRoot.fibreComponentHomeomorph _ _ _ _ _ _ a z he hz hcon⟩⟩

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
  contMDiffOn_comp_curve_iff split holo open_square onto hU

-- The identity function upstairs cannot descend. The regular fibres are disconnected.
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

-- On the fibre over one, z - 1 vanishes at one point and is nonzero
-- at the other. The minimum sees the component with exponent zero.
example : HasFibreRatioAt holo (factors true) 1 0 ∧
    (factors true).val 1 = 0 ∧ (factors true).val (-1) ≠ 0 := by
  have hn : ∀ x, square x ∉ ({1} : Set ℂ) → (factors true).val x ≠ 0 := by
    intro x hx
    change x - 1 ≠ 0
    intro h
    exact hx (by simp [square, sub_eq_zero.mp h])
  have hm : (factors true).val (-1) ≠ 0 := by
    change (-1 : ℂ) - 1 ≠ 0
    norm_num
  obtain ⟨q, hq, _⟩ := existsUnique_hasFibreRatioAt holo proper onto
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
    (presents_weightedSection lines factors a) transverse hm, le_fibreFloor_iff a 3 hm]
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
  exact coprime_gcd_of_presentations split (p := id) contMDiff_id Function.surjective_id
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
-- fibre. Its section has a finite positive order at the branch point.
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
  apply existsUnique_div_of_vanish_on_regular_fibre (LinearEquiv.refl ℂ (ℂ × ℂ))
    ProductProjection.proj_holo parameter (fun x _ ↦ ProductProjection.proj_surj x)
  rintro ⟨a, b⟩ (h : b = 0)
  exact h.symm ▸ hv a

-- At the branch value the reduced fibre is still a point, but its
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
abbrev V := fibreTube hp.continuous U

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

-- On the ramified fibre of the square map the unique ratio of a
-- simple zero is one half. Both sections use the same reduced equation.
private theorem half_ratio (q : ℚ) : HasFibreRatioAt holo (scalarSection z) 0 q ↔ q = 1 / 2 := by
  have hn : ∀ x, square x ∉ ({0} : Set ℂ) → (scalarSection z).val x ≠ 0 := by
    intro x hx
    change x ≠ 0
    rintro rfl
    exact hx (by simp [square])
  obtain ⟨q', _, huniq⟩ := existsUnique_hasFibreRatioAt holo proper onto
    (finite_singleton 0) hn 0
  have hhalf : HasFibreRatioAt holo (scalarSection z) 0 (1 / 2) := by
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

private theorem branch (b : ℂ) : HasFibreRatioAt holo (scalarSection z) b (branchRatio b) := by
  by_cases hb : b = 0
  · subst b
    exact (half_ratio _).mpr (by simp [branchRatio])
  · left
    refine ⟨by simp [branchRatio, hb], fun x hx ↦ ?_⟩
    change x ≠ 0
    exact fun he ↦ hb (hx.symm.trans (by simp [he, square]))

-- Dividing out full fibres leaves a simple zero for the fifth power,
-- and no zero at the branch point for the sixth.
example :
    HasFibreRatioAt holo (floorRemainder open_square proper.isClosedMap onto branch 5)
      0 (1 / 2) ∧
    (floorRemainder open_square proper.isClosedMap onto branch 6).val 0 ≠ 0 := by
  constructor
  · have h := hasFibreRatioAt_floorRemainder open_square proper.isClosedMap onto branch 5 0
    have hf : ⌊(5 : ℚ) / 2⌋₊ = 2 := by
      exact Nat.floor_eq_iff (by norm_num) |>.mpr (by norm_num)
    norm_num [floorDivisor_apply, branchRatio, hf] at h
    exact h
  · have h := hasFibreRatioAt_floorRemainder open_square proper.isClosedMap onto branch 6 0
    obtain ⟨x, hx, hn⟩ := (h.eq_zero_iff (onto 0)).mp (by
      norm_num [floorDivisor_apply, branchRatio])
    have hz : x = 0 := by simpa [square] using hx
    exact hz ▸ hn

theorem ratio (b : ℂ) : HasFibreRatioAt hp u b (q b) := by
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
  ⟨floorDirectImageIso split hp ho Function.surjective_id isProperMap_id
    connected ratio k⟩

example (k : ℕ) : ∃ e : (CurveDivisor.line (D k)).sections ≃ₗ[ℂ] ((trivial ℂ ℂ).power k).sections,
    e (CurveDivisor.canonicalSection _ (floorDivisor_nonneg ho hc
      Function.surjective_id ratio k)) = (trivial ℂ ℂ).powSection u k :=
  ⟨floorSectionsEquiv split hp ho Function.surjective_id isProperMap_id
    connected ratio k,
    verticalSectionsEquiv_canonicalSection split hp ho Function.surjective_id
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

-- The fibre at one consists of the two coordinate axes. Removing the fibre
-- at zero leaves a family over the punctured line with a singular fibre.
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

theorem connected_fibre (b : ℂ) : IsConnected (productPlusOne ⁻¹' {b}) := by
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

abbrev Source := fibreTube holo.continuous base

instance : ConnectedSpace Source := by
  have hd : Dense {b : ℂ | IsPreconnected (productPlusOne ⁻¹' {b})} :=
    dense_univ.mono (fun b _ ↦ (connected_fibre b).isPreconnected)
  exact isConnected_iff_connectedSpace.mp
    (isConnected_preimage_of_dense_fibres holo.continuous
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
    (fun b _ ↦ (isConnected_fibre_tubeProjection holo.continuous b
      (connected_fibre b.val)).isPreconnected)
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
    ∃ (s : canonicalPower Total (fibreTube (projection Y).continuous U) 12)
      (hs : ∀ x, s.val x ≠ 0) (a : CanonicalRoot (n := 12) s (by decide) hs),
      Nat.card a.componentGroup = d ∧
      IsProperMap (tubeProjection (projection Y).continuous U ∘ a.componentBase) ∧
      ∀ c : U, IsConnected ((tubeProjection (projection Y).continuous U ∘ a.componentBase) ⁻¹' {c}) ∧
        fibreOrder (LinearEquiv.refl ℂ Total) (projection Y) surjective_mfderiv_product_snd c.val = d ∧
        IsCoveringMap (componentFibreBase (projection Y) c a) ∧
        (let C := componentFibreAtlas (LinearEquiv.refl ℂ Total) (projection Y)
          surjective_mfderiv_product_snd c a
         letI := C.chartedSpace
         P ↥((tubeProjection (projection Y).continuous U ∘ a.componentBase) ⁻¹' {c}))

theorem connected_fibres [ConnectedSpace Y] (c : ℂ) :
    IsConnected ((Prod.snd : Y × ℂ → ℂ) ⁻¹' {c}) := by
  let A := regularFibreAtlas (LinearEquiv.refl ℂ Total) (projection Y) c
    (fun x _ ↦ surjective_mfderiv_product_snd x)
  let := A.chartedSpace
  exact isConnected_iff_connectedSpace.mpr
    ((productFibreEquiv Surface ℂ Y c).toHomeomorph.connectedSpace_iff.mpr inferInstance)

open LineCocycle CategoryTheory in
-- No section over a tube or descent map is supplied, even above zero.
example [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] :
    ∃ A : LineCocycle ℂ ℂ ℂ, Nonempty (A.moduleSheaf ≅
      (holomorphicPushforward (projection Y)).obj (trivial Total (Y × ℂ)).moduleSheaf) := by
  let e := LinearEquiv.refl ℂ Total
  have hpr : IsProperMap (Prod.snd : Y × ℂ → ℂ) := isProperMap_snd_of_compactSpace
  apply exists_directImageLine_off_discrete e (projection Y) hpr
    (isClosed_singleton (x := (0 : ℂ))) (Set.finite_singleton _).isDiscrete
    (fun _ _ x _ ↦ surjective_mfderiv_product_snd x)
  intro b _
  let C := regularFibreAtlas e (projection Y) b (fun x _ ↦ surjective_mfderiv_product_snd x)
  let := C.chartedSpace
  let := C.isManifold
  let := isConnected_iff_connectedSpace.mp (connected_fibres Y b)
  let : CompactSpace ↥((Prod.snd : Y × ℂ → ℂ) ⁻¹' {b}) :=
    isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)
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
    let C := regularFibreAtlas e (projection Y) b (fun x _ ↦ hd x)
    let := C.chartedSpace
    let := C.isManifold
    let := isConnected_iff_connectedSpace.mp (connected_fibres Y b)
    let : CompactSpace ↥((Prod.snd : Y × ℂ → ℂ) ⁻¹' {b}) := isCompact_iff_compactSpace.mp
      (isProperMap_snd_of_compactSpace.isCompact_preimage (isCompact_singleton (x := b)))
    let U := L.domain (L.indexAt b)
    let c : U := ⟨b, L.mem_domain b⟩
    let s := L.pullbackOn (projection Y) U (L.localFrame (le_refl U))
    have ht : (K.pullback C.contMDiff_val).IsTrivial :=
      ⟨K.restrictToRegularFibre e (projection Y) c (fun x _ ↦ hd x) s,
        fun x ↦ L.localFrame_ne_zero (le_refl U) (tubeProjection (projection Y).continuous U
          (fibreToTube (projection Y) c x))⟩
    exact ht.finrank_eq_one
  · intro b
    let U := L.domain (L.indexAt b)
    let c : U := ⟨b, L.mem_domain b⟩
    refine ⟨U, c.property, L.pullbackOn (projection Y) U (L.localFrame (le_refl U)),
      (K.restrictToRegularFibre_ne_zero_iff e (projection Y) c _ _).mpr ?_⟩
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
  let := ChartedSpace.secondCountable_of_sigmaCompact Surface Y
  let e := LinearEquiv.refl ℂ Total
  have hs : Function.Surjective (Prod.snd : Y × ℂ → ℂ) := Prod.snd_surjective
  have ho := isOpenMap_of_surjective_to_curve (projection Y) hs
  have hpr : IsProperMap (Prod.snd : Y × ℂ → ℂ) := isProperMap_snd_of_compactSpace
  have hc (b : ℂ) (_ : ∀ x : Y × ℂ, x.2 = b →
      Function.Surjective (mfderiv 𝓘(ℂ, Total) 𝓘(ℂ) Prod.snd x)) :
      IsPreconnected ((Prod.snd : Y × ℂ → ℂ) ⁻¹' {b}) := (connected_fibres Y b).isPreconnected
  exact ⟨L.bijective_pullbackOn_curve e (projection Y) ho hs hpr hc U,
    L.bijective_pullbackSections_curve e (projection Y) ho hs hpr hc,
    PicardGroup.injective_pullback_curve e (projection Y) ho hs hpr hc,
    L.curvePullbackDirectImageIso e (projection Y) ho hs hpr hc,
    L.curvePullbackDirectImageIso_hom_app e (projection Y) ho hs hpr hc U⟩

open LineCocycle CategoryTheory in
-- Test nonvanishing on a positive-dimensional fibre using the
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
    (connected_fibres Y b).isPreconnected ?_⟩
  let C := regularFibreAtlas (LinearEquiv.refl ℂ Total) (projection Y) b
    (fun x _ ↦ surjective_mfderiv_product_snd x)
  let := C.chartedSpace
  let := C.isManifold
  refine ⟨1, by decide, ?_⟩
  rw [Nat.cast_one, power_one]
  exact isTrivial_trivial _ _

-- A common exponent need not be the exact order. On a surface of
-- order six the positive twelfth power gives a frame near any fibre,
-- while every section of the negative sixth power extends as well.
example [CompactSpace Y] [ConnectedSpace Y] (h : canonicalOrder Surface Y = 6) (b : ℂ) :
    (∃ (W : Opens ℂ) (s : canonicalPower Total (fibreTube (projection Y).continuous W) 12),
       b ∈ W ∧ ∀ x, s.val x ≠ 0) ∧
    ∃ W : Opens ℂ, b ∈ W ∧ ∀ c : W,
      Function.Surjective (fibreRestrictionFromTube (LinearEquiv.refl ℂ Total) (projection Y)
        surjective_mfderiv_product_snd c (-6)) := by
  let e := LinearEquiv.refl ℂ Total
  have hpr : IsProperMap (Prod.snd : Y × ℂ → ℂ) := isProperMap_snd_of_compactSpace
  have he (c : ℂ) : fibreOrder e (projection Y) surjective_mfderiv_product_snd c = 6 :=
    (fibreOrder_product_snd c).trans h
  constructor
  · exact exists_tube_frame_of_fibreOrder_dvd e (projection Y) surjective_mfderiv_product_snd hpr
      (connected_fibres Y) (by decide : 0 < 12) (fun c ↦ by rw [he]; decide) b
  · apply exists_surjective_fibreRestrictionFromTube e (projection Y)
      surjective_mfderiv_product_snd hpr (-6) _ b
    intro c
    let : CompactSpace ↥((Prod.snd : Y × ℂ → ℂ) ⁻¹' {c}) :=
      isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)
    let := isConnected_iff_connectedSpace.mp (connected_fibres Y c)
    rw [fibreSectionDimension_canonical_of_order e (projection Y)
      surjective_mfderiv_product_snd c (by rw [he]; decide) (-6), he]
    decide

-- The chosen section vanishes over b - 1 and is a frame over b.
-- Only the latter fact is used to pass to a smaller neighborhood.
theorem order_from_extensions [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    (s : canonicalPower Surface Y 12) (hs : ∀ y, s.val y ≠ 0) :
    IsLocallyConstant (fibreOrder (LinearEquiv.refl ℂ Total) (projection Y)
      surjective_mfderiv_product_snd) := by
  have hpos : 0 < canonicalOrder Surface Y := by
    have hmem : 12 ∈ trivialDegrees Surface Y := mem_trivialDegrees_iff.mpr ⟨s.val, s.property, hs⟩
    have hdiv := (mem_trivialDegrees_iff_order_dvd _ _ _).mp hmem
    exact Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hdiv)
  refine isLocallyConstant_fibreOrder_of_extension _ _ _ isProperMap_snd_of_compactSpace
    (connected_fibres Y) (fun b ↦ ?_) ?_
  · rw [fibreOrder_product_snd]; exact hpos
  intro b
  let t : canonicalPower ℂ ℂ 12 := ⟨fun z ↦ z - b + 1,
    mem_canonicalPower_model_iff.mpr ((contDiff_id.sub contDiff_const).add contDiff_const)⟩
  let W : Opens ℂ := ⊤
  let u := canonicalPowerToOpen (fibreTube (projection Y).continuous W) 12 (canonicalPowerProduct 12 s t)
  refine ⟨W, trivial, 12, u, by decide, ?_⟩
  let y := Classical.arbitrary Y
  let x : ↥((Prod.snd : Y × ℂ → ℂ) ⁻¹' {b}) := ⟨(y, b), rfl⟩
  have h := (fibreRestrictionFromTube_ne_zero_iff (LinearEquiv.refl ℂ Total) (projection Y)
    surjective_mfderiv_product_snd (W := W) ⟨b, trivial⟩ 12 u x).mpr
    (show s.val y * (b - b + 1) ≠ 0 by simp [hs y])
  intro hzero
  exact h (congrArg (fun v ↦ v.val x) hzero)

theorem family_cover (X : Type) [TopologicalSpace X] [ChartedSpace Surface X]
    [IsManifold 𝓘(ℂ, Surface) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    {d : ℕ} (he : canonicalOrder Surface X = d) (h12 : 12 ∈ trivialDegrees Surface X) :
    ∃ (U : Opens ℂ), 0 ∈ U ∧ ConnectedSpace (fibreTube (projection X).continuous U) ∧
    ∃ (s : canonicalPower Total (fibreTube (projection X).continuous U) 12)
      (hs : ∀ x, s.val x ≠ 0) (a : CanonicalRoot (n := 12) s (by decide) hs),
      Nat.card a.componentGroup = d ∧
      IsProperMap (tubeProjection (projection X).continuous U ∘ a.componentBase) ∧
      ∀ c : U, IsConnected ((tubeProjection (projection X).continuous U ∘ a.componentBase) ⁻¹' {c}) ∧
        fibreOrder (LinearEquiv.refl ℂ Total) (projection X) surjective_mfderiv_product_snd c.val = d ∧
        IsCoveringMap (componentFibreBase (projection X) c a) := by
  obtain ⟨f, hf, hf₀⟩ := mem_trivialDegrees_iff.mp h12
  let s : canonicalPower Surface X 12 := ⟨f, hf⟩
  let t : canonicalPower ℂ ℂ 12 :=
    ⟨fun _ ↦ 1, mem_canonicalPower_model_iff.mpr contDiff_const⟩
  let v : canonicalPower Total (X × ℂ) 12 := canonicalPowerProduct 12 s t
  have hv : ∀ x, v.val x ≠ 0 := canonicalPowerProduct_ne_zero 12 s t hf₀ (fun _ ↦ one_ne_zero)
  have hpr : IsProperMap (Prod.snd : X × ℂ → ℂ) := isProperMap_snd_of_compactSpace
  obtain ⟨U, hU, -, -, hcon, hall⟩ := exists_tube_connected_componentProjection
    (projection X) surjective_mfderiv_product_snd hpr (connected_fibres X)
    (show (0 : ℂ) ∈ (⊤ : Opens ℂ) from trivial)
  let := hcon
  let w := canonicalPowerToOpen (fibreTube (projection X).continuous U) 12 v
  have hw : ∀ x, w.val x ≠ 0 := fun x ↦ hv x.val
  obtain ⟨a, -⟩ := CanonicalRoot.surjective_base (s := w) (n := 12)
    (hn := by decide) (hs := hw) (Classical.arbitrary _)
  refine ⟨U, hU, hcon, w, hw, a, ?_, isProperMap_componentProjection (projection X) a hpr, ?_⟩
  · let c : U := ⟨0, hU⟩
    let : ConnectedSpace ↥((Prod.snd : X × ℂ → ℂ) ⁻¹' {c.val}) :=
      isConnected_iff_connectedSpace.mp (connected_fibres X c.val)
    let : CompactSpace ↥((Prod.snd : X × ℂ → ℂ) ⁻¹' {c.val}) :=
      isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)
    rw [← fibreOrder_eq_card_componentGroup (LinearEquiv.refl ℂ Total) (projection X)
      surjective_mfderiv_product_snd c a (hall a c).isPreconnected]
    exact (fibreOrder_product_snd c.val).trans he
  · intro c
    exact ⟨hall a c, (fibreOrder_product_snd c.val).trans he,
      isCoveringMap_componentFibreBase (LinearEquiv.refl ℂ Total) (projection X)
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
  let A := regularFibreAtlas (LinearEquiv.refl ℂ Total) (projection X) c.val
    (fun x _ ↦ surjective_mfderiv_product_snd x)
  let := A.chartedSpace
  let := A.isManifold
  let : ConnectedSpace ↥((Prod.snd : X × ℂ → ℂ) ⁻¹' {c.val}) :=
    isConnected_iff_connectedSpace.mp (connected_fibres X c.val)
  let j := (productFibreEquiv Surface ℂ X c.val).symm
  let : CompactSpace ↥((Prod.snd : X × ℂ → ℂ) ⁻¹' {c.val}) :=
    j.surjective.compactSpace j.continuous
  have ht := (hasTorusCover_iff_of_compact_localDiffeomorph
    (productFibreEquiv Surface ℂ X c.val).isLocalDiffeomorph).mpr h
  exact torus_componentFibre (LinearEquiv.refl ℂ Total) (projection X)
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
-- the surface above the fibre is primary and has first Betti number three.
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
  let A := regularFibreAtlas (LinearEquiv.refl ℂ Total) (projection X) c.val
    (fun x _ ↦ surjective_mfderiv_product_snd x)
  let := A.chartedSpace
  let := A.isManifold
  let : ConnectedSpace ↥((Prod.snd : X × ℂ → ℂ) ⁻¹' {c.val}) :=
    isConnected_iff_connectedSpace.mp (connected_fibres X c.val)
  let j := (productFibreEquiv Surface ℂ X c.val).symm
  let : CompactSpace ↥((Prod.snd : X × ℂ → ℂ) ⁻¹' {c.val}) :=
    j.surjective.compactSpace j.continuous
  have ht := h.of_compact_localDiffeomorph (productFibreEquiv Surface ℂ X c.val).isLocalDiffeomorph
  let C := componentFibreAtlas (LinearEquiv.refl ℂ Total) (projection X)
    surjective_mfderiv_product_snd c a
  let := C.chartedSpace
  have hz := primaryCover_componentFibreBase (LinearEquiv.refl ℂ Total) (projection X)
    surjective_mfderiv_product_snd c a hc'.isPreconnected ht
  exact ⟨hz.primary, hz.primary.2.1⟩

-- Different positive exponents and a prescribed point over the same base.
-- The two total root spaces cannot be identified fibrewise in this example.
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

-- A fibre with a disconnected full cover uses only the component degree.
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
  exact (a.card_fibre_componentBase y).trans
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
  fibre := squareLattice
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
  let A : AffineFibreMap := ⟨0, 0, 0, 1, 0⟩
  have hm : A.MapsPeriods quadraticPeriods quadraticPeriods := by
    refine ⟨by simp [A], fun g ↦ ⟨quadraticPeriods.vertical g.u, ?_, ?_⟩⟩
    · simp [A, KodairaData.vertical]
    · simp [A, KodairaData.vertical]
  have hp := quadraticPeriods.presentation
  obtain ⟨f, ⟨hf, he⟩, _⟩ := hp.descend hp hm
  let p := quadraticPeriods.proj
  have hj (z w : ℂ) : f (p (z, w)) = p (0, z) := by
    simpa only [Function.comp_apply, AffineFibreMap.apply, A, zero_mul, one_mul, zero_add,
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
  let C := regularFibreAtlas e P.parameter_holomorphic b (fun x _ ↦ P.parameter_surjective_mfderiv x)
  let := C.chartedSpace
  let := C.isManifold
  let : CompactSpace ↥(P.parameter ⁻¹' {b}) :=
    isCompact_iff_compactSpace.mp (P.parameter_proper.isCompact_preimage isCompact_singleton)
  let := isConnected_iff_connectedSpace.mp (P.connected_fibre b)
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
    ⟨rfl, P.connected_fibre u, (P.proper_family.2.2.2.2 u).1⟩⟩

-- The pullback is a submersion even over a critical point of the parameter map.
example (P : InouePlus) :
    ∃ hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ (fun u : ℂ ↦ u * u),
      IsProperMap (P.toBase hf) ∧
      Manifold.IsSubmersion 𝓘(ℂ, (ℂ × ℂ) × ℂ) 𝓘(ℂ, ℂ) ∞ (P.toBase hf) ∧
      Nonempty (deck (P.coverMap hf) ≃* P.d.extension.group) := by
  refine ⟨contMDiff_id.mul contMDiff_id, ?_⟩
  exact ⟨P.toBase_proper _, P.toBase_submersion _, (P.universal_cover _).2.2.1⟩

-- The same real character is nonzero on every fibre and zero on all punctured discs.
example (P : InouePlus) (b : ℂ) (f : C(UpperDisc.disc, P.Total))
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, (ℂ × ℂ) × ℂ) ∞ f) :
    P.familyCover.logPeriod.comp (FirstHomology.map f) = 0 ∧
      ∃ a : FirstHomology (P.parameter ⁻¹' {b}), 0 < P.familyCover.logPeriod
        (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ :
          C(P.parameter ⁻¹' {b}, P.Total)) a) :=
  ⟨P.familyCover.logPeriod_zero_disc f hf, P.familyCover.logPeriod_positive_on_fibre b⟩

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
  exact ⟨_, hπ.logPeriod_ne_zero, hπ.logPeriod_positive_on_fibre, hπ.logPeriod_zero_disc⟩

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

-- The deleted fibre is singular at the origin and has a multiple component.
example : HasConnectedTrace {z : ℂ × ℂ | z.1 ^ 2 * z.2 ≠ 0} := by
  let f : ℂ × ℂ → ℂ := fun z ↦ z.1 ^ 2 * z.2
  have hf : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) ∞ f :=
    (show ContDiff ℂ ∞ f by unfold f; fun_prop).contMDiff
  have hn : ¬ ∀ x y, f x = f y := by
    intro h
    simpa [f] using h (0, 0) (1, 1)
  exact hasConnectedTrace_compl_fibres hf hn (isClosed_singleton (x := (0 : ℂ)))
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

abbrev U := fibreTube holo.continuous PuncturedLine.base

theorem complement : IsAnalyticComplement (ℂ × ℂ) ℂ U := by
  apply isAnalyticComplement_fibreTube holo
  change IsDiscrete (({0}ᶜ : Set ℂ)ᶜ)
  rw [compl_compl]
  exact subsingleton_singleton.isDiscrete

-- The singular fibre has two branches, one with multiplicity two.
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

-- The period is evaluated on the original fibres, without choosing strata.
example {X B : Type} [TopologicalSpace X] [ChartedSpace C3 X] [ConnectedSpace X]
    [IsManifold 𝓘(ℂ, C3) ∞ X] [TopologicalSpace B] [T1Space B] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ, ℂ) ∞ B] {p : X → B} (hp : ContMDiff 𝓘(ℂ, C3) 𝓘(ℂ, ℂ) ∞ p)
    (V : Opens B) (hn : (V : Set B).Nonempty) (hd : ((V : Set B)ᶜ).Finite)
    (h : IsLocallyUpperFamily 𝓘(ℂ, C3)
      (⟨tubeProjection hp.continuous V, continuous_tubeProjection _ _⟩ :
        C(fibreTube hp.continuous V, V))) :
    ∃ M : FirstHomology X →+ ℝ, ∀ b ∈ V, ∃ a : FirstHomology (p ⁻¹' {b}),
      0 < M (FirstHomology.map
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(p ⁻¹' {b}, X)) a) := by
  obtain ⟨M, _, _, he⟩ := h.exists_positive_period_of_fibres hp hd.isDiscrete hn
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
    (fun b _ ↦ (fibreOrder_product_snd b).trans (canonicalOrder_translationQuotient periods))
  have hzero : Q = 0 := by
    ext b
    exact hQ b (notMem_empty b)
  subst Q
  refine ⟨A, fun k ↦ (h k).2.trans ?_⟩
  obtain ⟨i⟩ := (picardClass_eq_iff (roundedLine A 0 k) (A.power k)).mp (by
    rw [picardClass_roundedLine_zero, picardClass_power, zpow_natCast])
  exact i.finrank_eq

-- Fibre order six and an exponent of twelve, with one marked value.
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
      change fibreOrder e hp' hd b ∣ 12
      rw [fibreOrder_product_snd, he]
      decide)
  exact ⟨Y, tY, cY, mY, he, A, Q, hQ, fun k ↦ (h k).2⟩

-- Identify the base line with the sixth canonical power, of degree −12.
-- Every positive plurigenus vanishes even though the fibre order is six.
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
  obtain ⟨A, φ, Q, _, _, hQ, h, _, hkod, hord⟩ := exists_canonicalOrder_of_fibreOrder e hp'
    isProperMap_snd_of_compactSpace Set.finite_empty (fun _ _ x _ ↦ hd x)
    (fun b _ ↦ connected_projection Y b) (by decide : 0 < 6) (fun b _ ↦ by
      change fibreOrder e hp' hd b = 6
      rw [fibreOrder_product_snd, he])
  have hz : Q = 0 := by
    ext b
    exact hQ b (notMem_empty b)
  let : SecondCountableTopology (Y × RiemannSphere) :=
    ChartedSpace.secondCountable_of_sigmaCompact ((ℂ × ℂ) × ℂ) _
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
  obtain ⟨A, _, Q, _, _, hQ, h, _, _⟩ := exists_plurigenus_of_fibreOrder e hp'
    isProperMap_snd_of_compactSpace Set.finite_empty (fun _ _ x _ ↦ hd x)
    (fun b _ ↦ connected_projection Y b) (by decide : 0 < 6) (fun b _ ↦ by
      change fibreOrder e hp' hd b = 6
      rw [fibreOrder_product_snd, he])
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

-- The identity family has a genuine marked fibre. The divisor and its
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

theorem proportional (b : RiemannSphere) : HasProportionalFibreAt hp u b (q b) :=
  hasProportionalFibreAt_pullback split hp infinityDivisor infinityDivisor_nonneg regular b

theorem r (b : RiemannSphere) : HasFibreRatioAt hp u b (q b) :=
  (proportional b).hasFibreRatioAt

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
  let _ : SecondCountableTopology RiemannSphere :=
    ChartedSpace.secondCountable_of_sigmaCompact ℂ _
  rw [← plurigenus_eq_roundedDegree split hp ho Function.surjective_id isProperMap_id
    connected r A formula degree_A k, sphere_plurigenus, ite_eq_right hk.ne']

open CategoryTheory

-- The identity family distinguishes the adjunction from invertibility.
-- The identity multiplier gives the canonical direct image.
abbrev Omega := canonicalLine ℂ RiemannSphere

def unitMap : (Omega.pullback hp).Hom Omega := Hom.identity Omega

theorem unitRatio (b : RiemannSphere) : HasFibreRatioAt hp unitMap b 0 :=
  .inl ⟨rfl, fun _ _ ↦ one_ne_zero⟩

theorem unitIso : CategoryTheory.IsIso (directMap hp unitMap) := by
  let _ : SecondCountableTopology RiemannSphere :=
    ChartedSpace.secondCountable_of_sigmaCompact ℂ _
  exact (isIso_directMap_iff_fibreRatio_lt_one split hp ho Function.surjective_id
    isProperMap_id connected (q := fun _ ↦ 0) unitRatio).mpr (fun _ ↦ zero_lt_one)

-- Even the negative signed powers have a nonzero restriction from
-- some tube, with no choice of an ambient global generator.
example (b : RiemannSphere) (m : ℤ) :
    ∃ (W : TopologicalSpace.Opens RiemannSphere) (hb : b ∈ W)
      (s : canonicalPower ℂ (fibreTube hp.continuous W) m),
      fibreRestrictionFromTube split hp
        (fun x ↦ by rw [mfderiv_id]; exact Function.surjective_id) ⟨b, hb⟩ m s ≠ 0 := by
  let _ : SecondCountableTopology RiemannSphere :=
    ChartedSpace.secondCountable_of_sigmaCompact ℂ _
  let φ := (Omega.power m).curvePullbackDirectImageIso split hp ho Function.surjective_id
    isProperMap_id connected
  exact exists_nonzero_fibreRestrictionFromTube_of_directImage split hp _ φ b

-- Recover the direct image on all powers from the isomorphism at k = 1.
example (k : ℕ) :
    Nonempty (((Omega.power k).tensor (CurveDivisor.line 0)).moduleSheaf ≅
        (holomorphicPushforward hp).obj (Omega.power k).moduleSheaf) := by
  let _ : SecondCountableTopology RiemannSphere :=
    ChartedSpace.secondCountable_of_sigmaCompact ℂ _
  let _ := unitIso
  let φ := CategoryTheory.asIso (directMap hp unitMap)
  have h : ∀ b, HasFibreRatioAt hp (evaluationHom hp φ.hom) b 0 := by
    intro b
    change HasFibreRatioAt hp (evaluationHom hp (directMap hp unitMap)) b 0
    rw [evaluationHom_directMap]
    exact unitRatio b
  have hD : floorDivisor ho isProperMap_id.isClosedMap Function.surjective_id
      (q := fun _ ↦ 0) h k = 0 := by
    ext b
    simp [floorDivisor_apply]
  rw [← hD]
  exact ⟨canonicalImageIsoOfEvaluation split hp ho Function.surjective_id
    isProperMap_id connected φ (q := fun _ ↦ 0) h k⟩

-- With the marked point retained, the same canonical line has a different
-- tensor decomposition. A full fibre prevents this particular comparison
-- from identifying the base line with the direct image.
example : ∃ φ : ((A.pullback hp).tensor L).Iso Omega,
    ¬ CategoryTheory.IsIso (directMap hp
      (show (A.pullback hp).Hom Omega from φ.toHomLine.sectionsEquiv u)) := by
  let _ : SecondCountableTopology RiemannSphere :=
    ChartedSpace.secondCountable_of_sigmaCompact ℂ _
  have hK : ((A.pullback hp).tensor L).picardClass = Omega.picardClass := by
    rw [picardClass_tensor, ← formula]
  obtain ⟨φ⟩ := (picardClass_eq_iff _ _).mp hK
  refine ⟨φ, fun hφ ↦ ?_⟩
  have ht := (isIso_directMap_tensor_iff split hp ho Function.surjective_id
    isProperMap_id connected φ r).mp hφ infinity
  simp [q, infinityDivisor, single_apply] at ht

-- Global sections need not map onto the fibre of the canonical line.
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

-- The bundle projection has positive-dimensional fibres. The canonical
-- frame gives the vertical section and all ratios are zero.
theorem primary_plurigenera {Y : Type} [TopologicalSpace Y] [ChartedSpace (ℂ × ℂ) Y]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y]
    (hY : IsPrimaryKodairaSurface (ℂ × ℂ) Y) (k : ℕ) : plurigenus (ℂ × ℂ) Y k = 1 := by
  have := hY.1.hausdorff
  have := hY.1.compact
  have := hY.1.connected
  let _ : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact (ℂ × ℂ) _
  obtain ⟨P, F, _, _, _, _, p, hp⟩ := hY.2.2
  have := compactSpace_complexTorus P
  have : ConnectedSpace (EllipticQuotient P) := hp.2.1.connectedSpace hp.1.continuous
  have hpr : IsProperMap p := hp.1.continuous.isProperMap
  have hK := (isTrivial_canonicalLine_power_iff (ℂ × ℂ) Y 1).mpr
    ((canonicalOrder_eq_one_iff _ _).mp hY.canonicalOrder_eq_one)
  rw [power_one] at hK
  obtain ⟨s, hs⟩ := hK
  have h (b : EllipticQuotient P) : HasFibreRatioAt hp.1 s b 0 :=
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
  have he := plurigenus_of_torsion_clearedLine (LinearEquiv.refl ℂ (ℂ × ℂ)) hp.1
    hp.isOpenMap hp.2.1 hpr (fun b _ ↦ hp.isPreconnected_fibre b)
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

section CriticalFibres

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
-- fibres, and no second countability assumption on the threefold.
example {X B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] [Nontrivial B] [TopologicalSpace X] [ChartedSpace C3 X]
    [IsManifold 𝓘(ℂ,C3) ∞ X] [ConnectedSpace X] [T2Space X]
    {f : X → B} (hf : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ) ∞ f) (hp : IsProperMap f)
    (e : C3 ≃ₗ[ℂ] (ℂ × ℂ) × ℂ)
    (h : IsLocallyUpperFamily 𝓘(ℂ, C3)
      (⟨tubeProjection hf.continuous (regularValueOpen e hf hp), continuous_tubeProjection _ _⟩ :
        C(fibreTube hf.continuous (regularValueOpen e hf hp), regularValueOpen e hf hp))) :
    (∀ b, IsPathConnected (f ⁻¹' {b})) ∧ firstBettiNumber B + 1 ≤ firstBettiNumber X :=
  ⟨h.isPathConnected_all_fibres e hf hp, h.firstBettiNumber_add_one_le_of_regular e hf hp⟩

end CriticalFibres

section LocalInoueModels

open Function
open scoped ComplexGeometry.InouePlus

example (d : InoueMatrix) :
    letI := productCharts (ℂ × ℂ) ℂ d.data.Surface ℂ
    HasLocalInoueModels ((ℂ × ℂ) × ℂ)
      (⟨Prod.snd, continuous_snd⟩ : C(d.data.Surface × ℂ, ℂ)) := by
  let := productCharts (ℂ × ℂ) ℂ d.data.Surface ℂ
  have := d.isInoueSurface.surface.connected
  exact (isHolomorphicFibreBundle_product_snd (ℂ × ℂ) ℂ d.data.Surface ℂ).hasLocalInoueModels
    d.isInoueSurface

-- The change of parameter has zero differential at the chosen point.
example (P : InouePlus) :
    let hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z : ℂ ↦ z * z) := contMDiff_id.mul contMDiff_id
    letI := (regularFibreAtlas (LinearEquiv.refl ℂ ((ℂ × ℂ) × ℂ))
      (P.toBase_holomorphic hg) 0 (fun x _ ↦ P.toBase_surjective_mfderiv hg x)).chartedSpace
    IsInoueSurface (ℂ × ℂ) ↥(P.toBase hg ⁻¹' {0}) :=
  P.isInoueSurface_pullbackFibre (contMDiff_id.mul contMDiff_id) 0

example {X B : Type} [TopologicalSpace X] [ChartedSpace C3 X] [IsManifold 𝓘(ℂ,C3) ∞ X]
    [ConnectedSpace X] [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] [LocallyCompactSpace B] {f : X → B}
    (hf : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ) ∞ f) (hp : IsProperMap f) (hX : firstBettiNumber X = 0) :
    ∃ b, (∀ x, f x = b → Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ) f x)) ∧
      ¬ HasInoueModelAt C3 (⟨f,hf.continuous⟩ : C(X,B)) b :=
  exists_regular_not_hasInoueModelAt hf hp.isClosedMap hX

-- In the bundle case it suffices to test a single actual regular fibre.
example {X B F : Type} [TopologicalSpace X] [ChartedSpace C3 X] [IsManifold 𝓘(ℂ,C3) ∞ X]
    [ConnectedSpace X] [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [TopologicalSpace F] [ChartedSpace C2 F] [IsManifold 𝓘(ℂ,C2) ∞ F] {f : X → B}
    (e : C3 ≃ₗ[ℂ] C2 × ℂ) (hf : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ) ∞ f) (hp : IsProperMap f)
    (h : IsHolomorphicFibreBundle C3 ℂ C2 F (tubeProjection hf.continuous (regularValueOpen e hf hp)))
    (hX : firstBettiNumber X = 0) (b : B)
    (hr : ∀ x, f x = b → Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ) f x)) :
    letI := (regularFibreAtlas e hf b hr).chartedSpace
    ¬ IsInoueSurface C2 ↥(f ⁻¹' {b}) :=
  h.not_isInoueSurface_regularFibre e hf hp hX hr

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
  have h := isAnalyticSubset_fibre
    (ContinuousLinearMap.fst ℂ ℂ ℂ).contMDiff (0 : ℂ)
  have k := isAnalyticSubset_fibre (ContinuousLinearMap.snd ℂ ℂ ℂ).contMDiff (0 : ℂ)
  exact (h.union k).locallyPathConnectedSpace

-- Intersect a fibre with the locus of rank at most one.
example {f : C3 → C2} (hf : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ,C2) ∞ f) (y : C2) :
    IsAnalyticSubset C3 ((f ⁻¹' {y}) ∩
      {x | finrank ℂ (modelDifferential C3 C2 f x).range < 2}) :=
  (isAnalyticSubset_fibre hf y).inter (isAnalyticSubset_rank_lt hf 2)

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

section ConnectedFibres

variable {X B : Type} [TopologicalSpace X] [ChartedSpace C3 X] [IsManifold 𝓘(ℂ,C3) ∞ X]
  [T2Space X] [PreconnectedSpace X] [TopologicalSpace B] [ChartedSpace C2 B]
  [IsManifold 𝓘(ℂ,C2) ∞ B] [T2Space B] [PreconnectedSpace B] {f : X → B}
  (hf : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ,C2) ∞ f) (hp : IsProperMap f) {b : B}
  (hb : ∀ x, f x = b → Function.Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ,C2) f x))
  (hc : IsConnected (f ⁻¹' {b}))

include hf hp hb hc

-- One connected regular fibre also controls fibres over critical values.
example (c : B) : IsPathConnected (f ⁻¹' {c}) :=
  isPathConnected_fibre_of_one_regularFibre hf hp hb hc c

example (x : X) :
    Function.Surjective (FundamentalGroup.map (⟨f,hf.continuous⟩ : C(X,B)) x) :=
  surjective_fundamentalGroup_map_of_one_regularFibre hf hp hb hc x

example : firstBettiNumber B ≤ firstBettiNumber X :=
  firstBettiNumber_le_of_one_regularFibre hf hp hb hc

example (L : FirstHomology (fibreTube hf.continuous (regularValueLocus hf hp)) →+ ℤ) :
    (∃! M : FirstHomology X →+ ℤ, M.comp (FirstHomology.map (⟨Subtype.val,
      continuous_subtypeVal⟩ : C(fibreTube hf.continuous (regularValueLocus hf hp), X))) = L) ↔
      chartMeridians C3 (fibreTube hf.continuous (regularValueLocus hf hp)) ⊆ L.ker := by
  let : Nonempty B := ⟨b⟩
  exact existsUnique_period_iff_regularTube_meridians hf hp
    (surjective_of_nonempty_regularFibre hf hp hb hc.nonempty)

end ConnectedFibres

section MarkedInoue

open RealUpperAffine

-- The abstract group may be fixed before choosing the presentation of a fibre.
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
  (H : IsInoueFibreCover p A) (e : C3 ≃ₗ[ℂ] C2 × ℂ)
  (hp : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ) ∞ π) (hpr : IsProperMap π)
  (hd : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ) π x))

include H e hp hpr hd

-- A single expanding action works for all fibres over a neighbourhood.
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
    (h : HasInoueFibresOn e hp V) : firstBettiNumber B + 1 ≤ firstBettiNumber X :=
  h.firstBettiNumber_add_one_le hd hn

variable (hpr : IsProperMap π)
  (h : ∀ b (hb : ∀ x, π x = b → Function.Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ) π x)),
    letI := (regularFibreAtlas e hp b hb).chartedSpace; IsInoueSurface C2 (π ⁻¹' {b}))

include hpr h

example : firstBettiNumber B + 1 ≤ firstBettiNumber X :=
  firstBettiNumber_add_one_le_of_inoue_regularFibres e hp hpr.isClosedMap h

-- Evaluate the same character on the original level sets of any two regular values.
example (c d : B)
    (hc : ∀ x, π x = c → Function.Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ) π x))
    (hd : ∀ x, π x = d → Function.Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ) π x)) :
    ∃ (L : FirstHomology X →+ ℝ) (a : FirstHomology (π ⁻¹' {c})) (b : FirstHomology (π ⁻¹' {d})),
      0 < L (FirstHomology.map (⟨Subtype.val,continuous_subtypeVal⟩ : C(π ⁻¹' {c},X)) a) ∧
      0 < L (FirstHomology.map (⟨Subtype.val,continuous_subtypeVal⟩ : C(π ⁻¹' {d},X)) b) := by
  obtain ⟨L,_,_,he⟩ := exists_positive_period_of_inoue_regularFibres e hp hpr.isClosedMap h
  obtain ⟨a,ha⟩ := he c hc
  obtain ⟨b,hb⟩ := he d hd
  exact ⟨L,a,b,ha,hb⟩

omit h in
example (hz : firstBettiNumber X = 0) :
    ∃ c, ∃ hc : ∀ x, π x = c → Function.Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ) π x),
      letI := (regularFibreAtlas e hp c hc).chartedSpace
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
      letI := (regularFibreAtlas e hp b hb).chartedSpace; IsInoueSurface C2 (π ⁻¹' {b})) :
    ∃ β : RealOneForm C3 X, β.Closed ∧
      ∀ b (hb : ∀ x, π x = b → Function.Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ) π x)),
        letI := (regularFibreAtlas e hp b hb).chartedSpace
        ∀ x : ↥(π ⁻¹' {b}), ∃ f : ℝ → ↥(π ⁻¹' {b}), ContMDiff 𝓘(ℝ) 𝓘(ℝ,C2) ∞ f ∧
          f 0 = x ∧ f 1 = x ∧ 0 < ∫ t in (0 : ℝ)..1, β.coeff (Subtype.val ∘ f) t 1 := by
  obtain ⟨β,hβ,hf⟩ := exists_fibre_generator_of_inoue_regularFibres e hp hp.continuous.isClosedMap h
  refine ⟨β,hβ,fun b hb ↦ ?_⟩
  let A := regularFibreAtlas e hp b hb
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

-- No assumptions on singular fibres, connectedness or a local product.
example (e : C3 ≃ₗ[ℂ] C2 × ℂ) (hp : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ) ∞ p)
    (h : bettiNumber X 2 = 0) (b : B)
    (hy : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,C3) 𝓘(ℂ) p x)) :
    let A := regularFibreAtlas e hp b hy
    letI := A.chartedSpace
    letI := A.isManifold
    letI := paracompactSpace_fibre hp.continuous b
    (canonicalLine C2 ↥(p ⁻¹' {b})).rationalFirstChern = 0 :=
  regularFibre_rationalFirstChern_of_bettiNumber_eq_zero e hp b hy h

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
    let A := regularFibreAtlas e hp b hy
    letI := A.chartedSpace
    letI := A.isManifold
    letI := paracompactSpace_fibre hp.continuous b
    IsMinimalSurface C2 ↥(p ⁻¹' {b}) ∧
      (canonicalLine C2 ↥(p ⁻¹' {b})).rationalFirstChern = 0 :=
  ⟨regularFibre_isMinimal_of_bettiNumber_eq_zero e hp b hy (by simp [C2]) h,
    regularFibre_rationalFirstChern_of_bettiNumber_eq_zero e hp b hy h⟩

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
    axis_smooth.intersectionOrder (LinearEquiv.refl ℂ (ℂ × ℂ)) hi 0 = n := by
  intro hi
  rw [axis_smooth.intersectionOrder_eq _ hi (axis_equation _)]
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
    let A := regularFibreAtlas e hp b hy
    letI := A.chartedSpace
    letI := A.isManifold
    letI := regularFibre_finiteCWType hp b hy e
    IsMinimalSurface C2 ↥(p ⁻¹' {b}) ∧ eulerChar ↥(p ⁻¹' {b}) = 0 := by
  have hs := regularFibre_surface_invariants e (by simp [C2]) hp b hy h
  exact ⟨hs.1, hs.2.2.2⟩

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
  (regularFibre_surface_bettiNumbers hp b hy (by simp [C3, finrank_prod]) h hc).2.2.2.mpr h₁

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

include hs e he hd in
example : divisorModule s K ≅ (holomorphicPushforward hi).obj (K.pullback hi).moduleSheaf :=
  hs.divisorModuleIso K hi e he hd

variable [T2Space B]

include hs e he hd in
example (q : ℕ) : moduleCohomology (divisorModule s K) q ≃ₗ[ℂ] (K.pullback hi).cohomology q :=
  hs.divisorCohomologyEquiv K hi e he hd q

example (x : K.cohomology 0) :
    (K.pullback hi).cohomologyZero
      (hs.divisorCohomologyEquiv K hi e he hd 0 (moduleCohomologyMap 0 (divisorProjection s K) x)) =
    K.pullbackSections hi (K.cohomologyZero x) :=
  hs.divisorCohomologyEquiv_projection_zero K hi e he hd x

include hs hi e he hd in
example : arithmeticGenus s = 1 - structureEulerChar F B :=
  hs.arithmeticGenus_eq_one_sub hi e he hd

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
  apply (isAnalyticSubset_fibre hp 0).irreducible_of_range hi
  ext p
  rcases p with ⟨x, y⟩
  simp [Set.mem_range, eq_comm]

theorem vertical_irreducible : IsIrreducibleAnalyticSubset (ℂ × ℂ) vertical := by
  have hp : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ Prod.fst := contDiff_fst.contMDiff
  have hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (fun z : ℂ ↦ ((0 : ℂ), z)) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  apply (isAnalyticSubset_fibre hp 0).irreducible_of_range hi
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
  (hd : IsDiscrete (U : Set B)ᶜ) (hn : (fibreTube hp.continuous U : Set X).Nonempty)
  (hb : bettiNumber X 2 = 0)

include hp hd hn hb

-- The deleted fibres can be singular and need not be reduced.
example (hb₁ : firstBettiNumber X = 0) :
    firstBettiNumber (fibreTube hp.continuous U) =
      (Nat.card (analyticComponents E (p ⁻¹' (U : Set B)ᶜ)) : ℕ∞) :=
  (isAnalyticHypersurface_fibreTube hp hd hn).firstBettiNumber_compl_eq_card
    (V := fibreTube hp.continuous U) (fun _ ↦ not_not.symm) hb hb₁

example [Subsingleton (FirstHomology X)] :
    ∃ b : Module.Basis (analyticComponents E (p ⁻¹' (U : Set B)ᶜ)) ℤ
      (FirstHomology (fibreTube hp.continuous U)), ∀ i,
        b i ∈ componentMeridians E (p ⁻¹' (U : Set B)ᶜ) (fibreTube hp.continuous U) i.val :=
  (isAnalyticHypersurface_fibreTube hp hd hn).exists_basis_componentMeridians
    (V := fibreTube hp.continuous U) (fun _ ↦ not_not.symm) hb

-- The same class restricts correctly on every compact holomorphically included fibre.
example {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hb₁ : firstBettiNumber X = 0) (a : RationalCohomology (fibreTube hp.continuous U) 1) :
    ∃ y : holomorphicCohomology E X 1, ∀ (b : U) [ChartedSpace F ↥(p ⁻¹' {b.val})]
      [CompactSpace ↥(p ⁻¹' {b.val})]
      (hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (Subtype.val : ↥(p ⁻¹' {b.val}) → X)),
      holomorphicCohomologyPullback hi 1 y =
        rationalToHolomorphic F ↥(p ⁻¹' {b.val}) 1
          (TopCat.singularCohomologyMap (TopCat.ofHom
            ⟨fibreToTube hp b, (isEmbedding_fibreToTube hp b).continuous⟩) 1 a) := by
  obtain ⟨y, hy⟩ := (isAnalyticHypersurface_fibreTube hp hd hn).exists_lift_on_maps
    (V := fibreTube hp.continuous U) (fun _ ↦ not_not.symm) hb hb₁ a
  refine ⟨y, ?_⟩
  intro b _ _ hi
  exact hy (contMDiff_fibreToTube hp b hi)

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

-- A smooth fibre of first Betti number one also controls the singular fibres.
example (hf : firstBettiNumber ↥(p ⁻¹' {a}) = 1) (b : RiemannSphere) :
    IsIrreducibleAnalyticSubset E (p ⁻¹' {b}) :=
  irreducible_fibres_sphere_of_firstBettiNumber_le_one hp hs hn hd ha hc hb₁ hb₂ hf.le b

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
    (c : parallelFibreClasses (⟨p, hp.continuous⟩ : C(X, B)) V n) :
    ∃! d : parallelFibreClasses (⟨p, hp.continuous⟩ : C(X, B)) U n,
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
        let A := regularFibreAtlas e hp b (fun x hx ↦ hd x (hx.symm ▸ hb))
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
      integralEvaluationEquiv X 2 (C.line e).firstChernLift :=
  (surfaceDuality X _).symm_apply_eq.mpr (C.surfaceDuality_firstChernLift hi he hd e).symm

example {S : Set X} (D : IsSmoothHypersurface ℂ E S) :
    D.intersectionWith hi e =
      surfaceIntersectionForm X (surface_finrank e) (C.line e).eulerClass (D.line e).eulerClass :=
  (C.intersectionWith_eq_cup hi he hd e D).trans (surfaceIntersectionForm_comm _ _ _)

example :
    surfaceIntersectionForm X (surface_finrank e)
      (integralEvaluationEquiv X 2 (C.line e).firstChernLift)
      (integralEvaluationEquiv X 2 (C.line e).firstChernLift) =
        (normalLine hi).degree :=
  (C.selfIntersection_eq_cup_firstChernLift hi he hd e).symm.trans
    (C.selfIntersection_eq_degree_normal hi e he hd)

example :
    surfaceIntersectionForm X (surface_finrank e)
        ((canonicalLine E X).eulerClass + (C.line e).eulerClass) (C.line e).eulerClass =
      2 * (curveGenus B : ℤ) - 2 := by
  rw [map_add, LinearMap.add_apply, ← (canonicalLine E X).degreeOnCurve_eq_cup hi he hd e C,
    ← C.selfIntersection_eq_cup hi he hd e]
  exact C.adjunction_genus hi e he hd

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

open ExceptionalNeighbourhood RiemannSphere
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
  {a b : ↥T.centres} {z : ℂ}

example (ha : (↑z : RiemannSphere) ∈ T.patch a) (hb : (↑z : RiemannSphere) ∈ T.patch b) :
    affineProject P a.val z (T.move a b z (S.sol.coeff b z 1)) = 1 :=
  (T.project_move (p := a) (q := b) (z := z) ha hb _).trans
    (S.sol.normal (i := b) (z := z) hb)

example (ha : z ∈ T.affineCover.U a) :
    ‖affineTangent E i a.val z‖ * ProjectiveGrowth.weight z ^ 2 ≤ T.bound ^ 3 :=
  (T.good_affine ha).norm_tangent (T.size_le ha)

end LocalNormalFrames

namespace ExceptionalNeighbourhoodTest

open PointBlowup
open scoped ComplexGeometry.RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  (e : E ≃L[ℂ] ℂ × ℂ) {i : RiemannSphere → X}

example (h : IsExceptionalCurveOfFirstKind E i) :
    ∃ D : PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) (PointBlowup e (0 : E)) X ∞,
      Set.range (exceptional e (0 : E)) ⊆ D.source ∧ D ∘ exceptional e (0 : E) = i := by
  obtain ⟨D,hD⟩ := ExceptionalNeighbourhood.exists_neighbourhood e h
  exact ⟨D,by rintro _ ⟨x,rfl⟩; exact (hD x).1,funext fun x ↦ (hD x).2⟩

example (a : X) :
    ∃ D : PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) (PointBlowup e (0 : E)) (PointBlowup e a) ∞,
      ∀ x : RiemannSphere, exceptional e (0 : E) x ∈ D.source ∧
        D (exceptional e (0 : E) x) = exceptional e a x :=
  ExceptionalNeighbourhood.exists_neighbourhood e (isExceptionalCurveOfFirstKind e a)

end ExceptionalNeighbourhoodTest

namespace ContractionTest

open PointBlowup
open scoped ComplexGeometry.RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  (e : E ≃L[ℂ] ℂ × ℂ) {i : RiemannSphere → X}

example (C : IsExceptionalCurveOfFirstKind E i) :
    ∃ D : Contraction e i, IsProperMap D.project ∧ Function.Surjective D.project ∧
      ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ D.project ∧ D.project ⁻¹' {D.centre} = Set.range i ∧
      ∀ x ∉ Set.range i, IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ D.project x := by
  obtain ⟨D⟩ := Contraction.of_exceptional e C
  exact ⟨D,D.proper,D.surjective,D.holomorphic,D.fibre_centre,fun _ ↦ D.isLocalDiffeomorphAt_project⟩

example (D : Contraction e i) :
    (∀ z, D.blowupEquiv (i z) = exceptional e D.centre z) ∧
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
    (centreLine e a hf hn).vanishingOrder (centreSection e a hf hn) b = 1 ↔
      Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) f b) :=
  centreOrder_eq_one_iff e a hf hn hb

example :
    (smooth_strictTransform e a D).intersectionWith (contMDiff_curveLift e a hf hn) e.toLinearEquiv =
      D.intersectionWith hf e.toLinearEquiv - if a ∈ S ∩ range f then 1 else 0 :=
  intersectionWith_strictTransform e a hf hn he hd D

example (h : ¬ range f ⊆ S) (ha : a ∈ S ∩ range f) :
    Disjoint (strictTransformSet e a S) (strictTransformSet e a (range f)) ↔
      D.intersectionWith hf e.toLinearEquiv = 1 :=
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
      IsVerticallyCentred (fun p ↦ F (p.1,φ p.1+p.2)) m :=
  exists_verticallyCentred h ho

variable (h : IsVerticallyCentred F m)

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
    IsVerticallyCentred G m ∧ ∃ l < k, verticalContact G j = l :=
  ⟨ht.isVerticallyCentred h ho, ht.exists_lt_contact h.analytic (by omega) hk⟩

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
      IsPlaneEquation s ψ G 0 ∧ IsVerticallyCentred G m :=
  h.exists_centred hv

example (h : IsPlaneEquation s φ F 0) {m : ℕ} (hc : IsVerticallyCentred F m)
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
  hs.intersectionRestrictionEquiv hi e he hd t

example (h : IsolatedCommonZeroAt s t (i b)) :
    localIntersection s t (i b) =
      ((K.pullback hi).vanishingOrder (K.pullbackSections hi t) b).toNat :=
  hs.localIntersection_eq_vanishingOrder hi he e hd h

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

example : moduleStalk (K.pullbackQuotient hi) x ≃ₗ[ℂ] fibreQuotient hi x :=
  K.pullbackQuotientStalkEquiv hi hc hf

example : Function.Surjective (fibrePullback hi x) ↔ Subsingleton ↥(i ⁻¹' {x}) ∧
    ∀ b, i b = x → Function.Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i b) :=
  surjective_fibrePullback_iff hi x

include hc hf in
example : Subsingleton (moduleStalk (K.pullbackQuotient hi) x) ↔
    Subsingleton ↥(i ⁻¹' {x}) ∧
      ∀ b, i b = x → Function.Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i b) :=
  K.subsingleton_pullbackQuotient_stalk_iff hi hc hf

example [T2Space M] (hp : IsProperMap i) :
    IsCoherent (K.pullbackQuotient hi) :=
  K.isCoherent_pullbackQuotient hi hp

end DirectImageStalks

noncomputable section IsolatedFibreQuotients

open holomorphicGerms

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M} {x : M}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i) (hf : (i ⁻¹' {x}).Finite)

include hf in
example [FiniteDimensional ℂ (fibreQuotient hi x)] :
    Nat.card ↥(i ⁻¹' {x}) ≤ finrank ℂ (fibreQuotient hi x) + 1 :=
  card_le_finrank_fibreQuotient_add_one hi hf

include hf in
example [FiniteDimensional ℂ (fibreQuotient hi x)] (hn : (i ⁻¹' {x}).Nonempty) :
    Nat.card ↥(i ⁻¹' {x}) = finrank ℂ (fibreQuotient hi x) + 1 ↔ ExtendsEqualValues hi x :=
  card_eq_finrank_fibreQuotient_add_one_iff hi hf hn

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
    FiniteDimensional ℂ (fibreQuotient hi x) :=
  finiteDimensional_fibreQuotient_of_isolated hi hp hf ho

end IsolatedFibreQuotients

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

namespace FibreComparisonExample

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

-- Work on the fibre divisor without reducing it.
example (h₂ : bettiNumber X 2 = 0) :
    ∃ β : holomorphicCohomology E X 1, ∀ b : RiemannSphere,
      holomorphicFibreRestriction hp b 1 β ≠ 0 := by
  obtain ⟨_, β, _, h⟩ := exists_integralFibreClass_sphere hp hsurj hc h₂
  exact ⟨β, fun b ↦ (h b).2.1⟩

-- Local frames of rank one suffice. No choice of a global frame is assumed.
example {ι : Type*} (H : HolomorphicModule.FrameCover (holomorphicFirstDirectImage hp) ι)
    (h₂ : bettiNumber X 2 = 0) :
    ∃ γ : integralFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) ⊤,
      HolomorphicModule.IsFrame (holomorphicFirstDirectImage hp)
        (U := ⊤) (moduleCohomologyZero _ (integralFirstToHolomorphic hp γ)) := by
  obtain ⟨γ, hγ, _⟩ := exists_integralFrame_sphere hp hsurj hc H h₂
  exact ⟨γ, hγ⟩

end FibreComparisonExample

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

-- On a regular fibre the assertion also holds in singular cohomology.
example {U : Opens B} (e : ↥U ≃ₜ ℂ) (b : U)
    (hd : ∀ x, p x ∈ U → p x ≠ b.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (a : U) (ha : ∀ x, p x = a.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) :
    Injective (RationalCohomology.pullback (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a) 1) :=
  injective_rationalPullback_tube_curve hp hpr hs e b hd a ha hc

end TubeRestrictionExample

namespace FibreCoefficientExample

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
    (he : localFibreValue hp b hb (∑ i, f i • s i) = 0) (j : I) :
    f j ⟨b, hb⟩ = 0 :=
  coeff_zero_of_localFibreValue hp b hb hn hpr hs f he j

end FibreCoefficientExample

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

namespace FibreLowerExample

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
  firstBetti_le_twice_card_regularFibre_sphere hp hsurj hc e b hd hv hs

-- A cohomology class on the fibre can be lifted near the chosen point.
example (h : let A := regularFibreAtlas e hp b hd
      letI := A.chartedSpace
      (↑(2 * Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {b}) 1)) : ℕ∞) ≤ bettiNumber ↥(p ⁻¹' {b}) 1) :
    let A := regularFibreAtlas e hp b hd
    letI := A.chartedSpace
    ∃ (D : Opens RiemannSphere) (hD : b ∈ D),
      Surjective ((holomorphicFirstGerm hp A.contMDiff_val (b := b) (fun z ↦ z.property)).app hD) :=
  exists_holomorphicFirstGerm_regularFibre_sphere hp hsurj hc e b hd h

end FibreLowerExample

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

variable (hβ : let A := regularFibreAtlas e hp b hd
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

-- One fibre detects rank two on the entire connected open.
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
    ∃ u ∈ componentMeridians E (q ⁻¹' {b}) (fibreTube hq V) (q ⁻¹' {b}),
      IntegralHomology.toRational (fibreTube hq V) 1 u ≠ 0 := by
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

-- Prescribe the second generator on all fibres of the regular part at once.
example :
    ∃! α : RationalCohomology (fibreTube hp.continuous U) 1,
      ∀ (a : U) (ha : a.val ∈ V),
        RationalCohomology.pullback (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a) 1 α =
          regularIntegralValue hp hpr hs hd ⟨a.val, ha⟩ t :=
  existsUnique_rationalClass_tube_of_integralFrame hp hpr hs e hd h b i hc hi t

-- The restriction at a regular centre is included.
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
      ∀ a : ↥(i ⁻¹' {x}), fibrePullback h.holomorphic x (ofFun hg) a ≠ 0 :=
  h.isolated_iff_fibrePullback_ne_zero hg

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
    let A := regularFibreAtlas e hp b hd
    letI := A.chartedSpace
    Fintype.card I ≤ Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {b}) 1) :=
  card_le_finrank_regularFibre_sphere hp hsurj hc e b hd hv hs

variable (hb : bettiNumber X 2 = 0)
  (hdim : let A := regularFibreAtlas e hp b hd
      letI := A.chartedSpace
      Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {b}) 1) ≤ 1)

include hb hdim

-- Only one regular value is needed.
example : finrank ℂ (holomorphicCohomology E X 1) = 1 :=
  finrank_holomorphicCohomology_one_of_fibre_sphere hp hsurj hc e b hd hb hdim

-- The same lift gives a global frame and describes the Chern kernel.
example (a : RiemannSphere) :
    ∃ β : holomorphicCohomology E X 1,
      HolomorphicModule.IsFrame (holomorphicFirstDirectImage hp)
        (U := ⊤) (moduleCohomologyZero _ (holomorphicFirstEdge hp β)) ∧
      ∀ L : PicardGroup E X, PicardGroup.chernClass L = 0 ↔
        ∃ c : ℂ, PicardGroup.exponentialClass (c • β) = L := by
  obtain ⟨_, _, β, _, _, _, _, hframe, _, _, hkernel⟩ :=
    exists_integralEdgeFrame_of_fibre_sphere hp hsurj hc e b hd hb hdim a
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

-- One fibre of irregularity two and first Betti number four suffices.
example (hv : (V : Set RiemannSphere).Nonempty) (hs : HolomorphicModule.IsFreeTuple s)
    (hfour : bettiNumber ↥(p ⁻¹' {b}) 1 = 4)
    (htwo : let A := regularFibreAtlas e hp b hd
      letI := A.chartedSpace
      Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {b}) 1) = 2) :
    Fintype.card I = 2 := by
  have hint : let A := regularFibreAtlas e hp b hd
      letI := A.chartedSpace
      (↑(2 * Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {b}) 1)) : ℕ∞) ≤ bettiNumber ↥(p ⁻¹' {b}) 1 := by
    dsimp only at htwo ⊢
    rw [htwo, hfour]
    norm_num
  exact (card_eq_finrank_regularFibre_sphere hp hsurj hc e b hd hint hv hs).trans htwo

-- The values of an actual frame give unique coordinates.
example (hb : b ∈ V) (hs : HolomorphicModule.IsFreeTuple s)
    (h : let A := regularFibreAtlas e hp b hd
      letI := A.chartedSpace
      (↑(2 * Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {b}) 1)) : ℕ∞) ≤ bettiNumber ↥(p ⁻¹' {b}) 1) :
    let A := regularFibreAtlas e hp b hd
    letI := A.chartedSpace
    ∀ t : holomorphicCohomology F ↥(p ⁻¹' {b}) 1, ∃! c : I → ℂ,
      (∑ i, c i • (holomorphicFirstGerm hp A.contMDiff_val (b := b) (fun z ↦ z.property)).app hb (s i)) = t :=
  existsUnique_fibreCoordinates_sphere hp hsurj hc e b hd hb hs h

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
example : Module.Finite ℤ (FirstHomology (fibreTube hp.continuous U)) :=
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
              τ • integralHolomorphicClass E (fibreTube hp.continuous W) 1 x =
                integralHolomorphicClass E (fibreTube hp.continuous W) 1 y :=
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
  {U : Opens B} (f : C(↥(fibreTube p.continuous U), Y))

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
      ∃ f : C(↥(fibreTube hp.continuous W), T), ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f ∧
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
      W ≤ O ∧ ∃ f : C(↥(fibreTube hp.continuous W),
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
  obtain ⟨e, _⟩ := D.exists_fibreHomeomorph z hz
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
  (D.surjOn_parameter_fibre_iff _).mpr (hg _ ⟨D.projection r, (D.parameter_pow r).symm⟩)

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
    ∃ D : RootPresentation E (fun x : fibreTube hp.continuous U ↦ curveParameter b.val (p x.val)),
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
      ∃ (f : C(↥(fibreTube hp.continuous W),
          AddAction.orbitRel.Quotient (normalizedPeriodPair hτ).lattice ℂ))
        (D : RootPresentation E (fun x : fibreTube hp.continuous W ↦ curveParameter b (p x.val))),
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
    ∃ D : RootPresentation E (fun x : fibreTube hp.continuous U ↦ curveParameter b.val (p x.val)),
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
    IsCompactDivisor (fibreDivisorSection hp b) :=
  compact_fibreDivisorSection hp b hpr h

variable [T2Space X] (d : finrank ℂ E = 2)
  (D : IsCompactDivisor (fibreDivisorSection hp b))
  [Fintype ↥(divisorComponents (fibreDivisorSection hp b))]
  (hc : IsConnected (p ⁻¹' {b}))
  (x : ↥(divisorComponents (fibreDivisorSection hp b)) → ℤ)

example : D.degree d (A.pullback hp) = 0 := D.degree_fibre_zero hp b d A

example : x ⬝ᵥ D.componentMatrix d *ᵥ x ≤ 0 := D.fibre_nonpos hp b d x

example : D.componentMatrix d *ᵥ x = 0 ↔ ∃ k : ℤ, ∀ i, x i = k * (D.primitiveWeight i : ℤ) :=
  D.fibre_kernel hp b d hc x

example : x ⬝ᵥ D.componentMatrix d *ᵥ x = 0 ↔ ∃ k : ℤ, ∀ i, x i = k * (D.primitiveWeight i : ℤ) :=
  D.fibre_eq_zero_iff hp b d hc x

example : D.primitiveDivisor.IsNumericallyConnected d :=
  D.fibre_primitive_numericallyConnected hp b d hc

example : D.IsNumericallyConnected d ↔ D.multiplicity = 1 :=
  D.fibre_isNumericallyConnected_iff hp b d hc

example (v : moduleCohomology (divisorStructureModule D.primitiveSection) 0) :
    ∃! c : ℂ, c • divisorOne D.primitiveSection = v :=
  D.existsUnique_constant_primitive_fibre hp b d hc v

example (h : ∀ x, s.val x = 0 → p x = b) (hk : ∀ i, (D.componentDivisor i).degree d L = 0) :
    ∃ (n : ℕ) (e : L.Iso (D.primitiveLine.power n)),
      e.sectionsEquiv s = D.primitiveLine.powSection D.primitiveSection n :=
  D.exists_iso_primitive_pow_of_fibre hp b d hc h hk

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
  (D : IsCompactDivisor (fibreDivisorSection hp b))
  (c : B) (H : IsCompactDivisor (fibreDivisorSection hp c))
  (hm : IsRelativelyMinimal E p) (hc : IsConnected (p ⁻¹' {b}))
  (hk : D.degree d (canonicalLine E X) = 0)

example (K : LineCocycle E X ι) : D.degree d K = H.degree d K :=
  D.degree_fibre_eq hp b d c H K

example : arithmeticGenus (fibreDivisorSection hp b) =
    arithmeticGenus (fibreDivisorSection hp c) :=
  D.fibre_arithmeticGenus_eq hp b d c H

example (hm' : IsMinimalSurface E X) : IsRelativelyMinimal E p :=
  hm'.isRelativelyMinimal p

example : ∀ i, (D.componentDivisor i).degree d (canonicalLine E X) = 0 :=
  D.fibre_component_canonical_zero hp b d hc hm hk

variable [Fintype ↥(divisorComponents (fibreDivisorSection hp b))]

example [Nontrivial ↥(divisorComponents (fibreDivisorSection hp b))]
    (i : ↥(divisorComponents (fibreDivisorSection hp b))) :
    D.componentMatrix d i i = -2 ∧ (D.component i).arithmeticGenus = 0 ∧
      ∃ j : RiemannSphere → X, IsEmbeddedRationalCurve E j ∧ range j = i.val :=
  D.fibre_component_of_reducible hp b d hc hm hk i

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

variable (D : IsCompactDivisor (fibreDivisorSection hp b))
  [Fintype ↥(divisorComponents (fibreDivisorSection hp b))]
  {U : Opens B} {t : HolomorphicFunction ℂ U}

example (hU : U ≤ CurveDivisor.domain (point b) b)
    (ht : ∀ z : U, t z = curveParameter b z.val) :
    ∃ j : (LineCocycle.trivial E (fibreTube hp.continuous U)).Iso
        ((D.primitiveLine.restrict (fibreTube hp.continuous U)).power D.multiplicity),
      j.sectionsEquiv (scalarSection (holomorphicPullback (contMDiff_tubeProjection hp U) t)) =
        (D.primitiveLine.restrict (fibreTube hp.continuous U)).powSection
          (D.primitiveLine.toOpen (fibreTube hp.continuous U) D.primitiveSection)
          D.multiplicity :=
  D.exists_primitiveParameterIso hp b hU ht

example (hb : b ∈ U) :
    HasTransverseArcs (fun j ↦ (D.equations.line j).restrict (fibreTube hp.continuous U))
      (fun j ↦ (D.equations.line j).toOpen (fibreTube hp.continuous U) (D.equations.sectionAt j)) :=
  D.tube_hasTransverseArcs hp b hb

example (hg : ∀ b, ∀ hb : b ∉ S, (regularFibreAtlas e hp b (hd b hb)).genus = 1) :
    ∀ b, ∀ hb : b ∉ S, (regularFibreAtlas e hp b (hd b hb)).order = 1 :=
  order_one_of_genus_one hp e hd hc hg

example : IsOpenMap p ∧ Surjective p ∧ ∀ b, IsConnected (p ⁻¹' {b}) :=
  isOpenMap_and_connected_fibres_off_finite hp hS hc

example (hg : ∀ b, ∀ hb : b ∉ S, (regularFibreAtlas e hp b (hd b hb)).genus = 1)
    (hm : IsRelativelyMinimal E p) :
    ∃ (A : LineCocycle ℂ B B) (φ : A.moduleSheaf ≅
        (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
      (Q : Function.locallyFinsupp B ℚ),
      (∀ b, HasProportionalFibreAt hp (evaluationHom hp φ.hom) b (Q b)) ∧
      (∀ x, p x ∉ S → (evaluationHom hp φ.hom).val x ≠ 0) ∧
      (∀ b ∉ S, Q b = 0) ∧
      (∀ (b : B) (D : IsCompactDivisor (fibreDivisorSection hp b))
        [Fintype ↥(divisorComponents (fibreDivisorSection hp b))],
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
  {q : ℚ} (hq : HasFibreRatioAt hp u b q) (h₁ : q < 1)

example (he : D.multiplicity = 1) : q = 0 := by
  obtain ⟨-,hs,hc'⟩ := isOpenMap_and_connected_fibres_off_finite hp hS hc
  have d : finrank ℂ E = 2 := e.finrank_eq.trans (by simp [finrank_prod])
  exact D.ratio_eq_zero_of_multiplicity_one hp b A d hs hm hS h (hc' b) hq h₁ he

example (d : finrank ℂ E = 2) (hn : D.IsNumericallyConnected d) : q = 0 := by
  obtain ⟨-,hs,hc'⟩ := isOpenMap_and_connected_fibres_off_finite hp hS hc
  exact D.ratio_eq_zero_of_numericallyConnected hp b A d hs hm hS h (hc' b) hq h₁ hn

end GeometricRatio

noncomputable section FibreNormalOrder

open CategoryTheory TopologicalSpace CurveDivisor
open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))
  (D : IsCompactDivisor (fibreDivisorSection hp b))
  [Fintype ↥(divisorComponents (fibreDivisorSection hp b))]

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
    orderOf (D.primitiveLine.restrict (fibreTube hp.continuous U)).picardClass =
      D.multiplicity :=
  D.orderOf_primitiveLine_tube hp b hpr hc hb hU

example (k : ℤ) : Nonempty (divisorStructureModule (fibreDivisorSection hp b) ≅
    divisorModule (fibreDivisorSection hp b) (D.primitiveLine.power k)) ↔
      (D.multiplicity : ℤ) ∣ k :=
  D.trivial_primitivePower_iff hp b hpr hc (fibreDivisorSection_zero_iff hp b) k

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

end FibreNormalOrder

noncomputable section FibreConstants

open CategoryTheory
open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))
  [PreconnectedSpace X] (d : Module.finrank ℂ E = 2)

example : Module.finrank ℂ (moduleCohomology
    (divisorStructureModule (fibreDivisorSection hp b)) 0) = 1 :=
  finrank_divisorStructure_fibre hp b hpr hc d

example (v : moduleCohomology (divisorStructureModule (fibreDivisorSection hp b)) 0) :
    ∃! c : ℂ, c • divisorOne (fibreDivisorSection hp b) = v :=
  existsUnique_constant_fibre hp b hpr hc d v

example (h : ∀ᶠ z in Filter.codiscrete B, IsConnected (p ⁻¹' {z})) :
    Module.finrank ℂ (moduleCohomology (divisorStructureModule (fibreDivisorSection hp b)) 0) = 1 :=
  finrank_divisorStructure_fibre_of_codiscrete hp b hpr d h

variable (D : IsCompactDivisor (fibreDivisorSection hp b))
  [Fintype ↥(divisorComponents (fibreDivisorSection hp b))]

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

end FibreConstants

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
      let A := regularFibreAtlas e h.parameter z hd
      letI := A.chartedSpace
      FactorsThroughEllipticAlbanese F (fun r : s ⁻¹' {z} ↦ x r.val) := by
  obtain ⟨hd, _, hf⟩ := h.fibres z hz he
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
    (hF : let A := regularFibreAtlas e hp a hd
          letI := A.chartedSpace
          IsBiellipticSurface F ↥(p ⁻¹' {a})) :
    IsConnected (p ⁻¹' {a}) ∧ bettiNumber ↥(p ⁻¹' {a}) 1 = 2 ∧
      ((canonicalLine E X).power 12).IsTrivialOnRegularFibre e hp a hd :=
  bielliptic_regularFibre e hp a hd hF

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
    let A := regularFibreAtlas e hp a hd
    letI := A.chartedSpace
    IsBiellipticSurface F ↥(p ⁻¹' {a}))

variable {ι : Type*} (H : HolomorphicModule.FrameCover (holomorphicFirstDirectImage hp) ι)

include hsurj hF H in
example (hb : bettiNumber X 2 = 0) (b : RiemannSphere)
    (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b})) (O : Opens RiemannSphere) (ho : b ∈ O) :
    ∃ (τ : ℂ) (hτ : 0 < τ.im) (W : Opens RiemannSphere), b ∈ W ∧ W ≤ O ∧
      ∃ (f : C(↥(fibreTube hp.continuous W),
          AddAction.orbitRel.Quotient (normalizedPeriodPair hτ).lattice ℂ))
        (D : RootPresentation E (fun x : fibreTube hp.continuous W ↦ curveParameter b (p x.val))),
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

variable [PreconnectedSpace X] (D : IsCompactDivisor (fibreDivisorSection hp b))
  [Fintype ↥(divisorComponents (fibreDivisorSection hp b))]

example : arithmeticGenus (fibreDivisorSection hp b) =
    (finrank ℂ (moduleCohomology (divisorStructureModule (fibreDivisorSection hp b)) 1) : ℤ) :=
  arithmeticGenus_eq_finrank_fibre hp b hpr hc d

example : (D.multiplicity : ℤ) ∣
    (finrank ℂ (moduleCohomology (divisorStructureModule (fibreDivisorSection hp b)) 1) : ℤ) - 1 :=
  D.multiplicity_dvd_finrank_sub_one hp b hpr hc d

variable [CompactSpace X] [CompactSpace B] [ConnectedSpace B]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))

example : finrank ℂ (moduleCohomology (divisorStructureModule (fibreDivisorSection hp b)) 1) =
    (regularFibreAtlas e hp c hd).genus :=
  finrank_divisorStructure_fibre_eq_genus hp c hc e hd b

example (hg : (regularFibreAtlas e hp c hd).genus = 0) : D.multiplicity = 1 :=
  D.multiplicity_eq_one_of_genus_zero hp b hc e c hd hg

example (hg : (regularFibreAtlas e hp c hd).genus = 1) (k : ℤ) :
    finrank ℂ (moduleCohomology (divisorModule D.primitiveSection (D.primitiveLine.power k)) 1) =
      if (D.multiplicity : ℤ) ∣ k then 1 else 0 :=
  D.finrank_normalPower_of_genus_one hp b hc e c hd hg k

end CompactRiemannRoch

noncomputable section ReducedMultipleFibre

open CategoryTheory
open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))

open CurveDivisor


variable (D : IsCompactDivisor (fibreDivisorSection hp b))
  [Fintype ↥(divisorComponents (fibreDivisorSection hp b))] (d : finrank ℂ E = 2)
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections}
  (A : LineCocycle E X κ) (H : IsCompactDivisor s)

example (hn : H.IsNumericallyConnected d)
    (hz : ∀ i, (H.componentDivisor i).degree d A = 0)
    (ht : ¬ Nonempty (divisorStructureModule s ≅ divisorModule s A)) :
    1 ≤ arithmeticGenus s :=
  H.arithmeticGenus_pos_of_nontrivial d A hn hz ht

variable (hm : 1 < D.multiplicity)

example (hr : L.IsReducedSection s (p ⁻¹' {b})) : 1 ≤ arithmeticGenus s :=
  D.arithmeticGenus_pos_of_reduced_fibre hp b hpr hc d hr hm

variable [CompactSpace X] (hmin : IsRelativelyMinimal E p)
  (hk : D.degree d (canonicalLine E X) = 0)

example : D.primitiveLine.IsReducedSection D.primitiveSection (p ⁻¹' {b}) :=
  D.primitive_isReduced_of_multiple hp b hc d hmin hk hm

example (i : ↥(divisorComponents (fibreDivisorSection hp b))) : D.weight i = D.multiplicity :=
  D.weight_eq_multiplicity_of_multiple hp b hc d hmin hk hm i

variable [PreconnectedSpace X] [CompactSpace B] [ConnectedSpace B]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hg : (regularFibreAtlas e hp c hd).genus = 1)

example : D.primitiveLine.IsReducedSection D.primitiveSection (p ⁻¹' {b}) :=
  D.primitive_isReduced_of_genus_one hp b hc e c hd hg hmin hm

example (i : ↥(divisorComponents (fibreDivisorSection hp b))) : D.weight i = D.multiplicity :=
  D.weight_eq_multiplicity_of_genus_one hp b hc e c hd hg hmin hm i

end ReducedMultipleFibre

noncomputable section SmoothFibreCoefficient

open CategoryTheory Function IsManifold

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))

open CurveDivisor


variable (D : IsCompactDivisor (fibreDivisorSection hp b))
  [Fintype ↥(divisorComponents (fibreDivisorSection hp b))] (d : finrank ℂ E = 2)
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

end SmoothFibreCoefficient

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

example (hg : ∀ b, ∀ hb : b ∉ S, (regularFibreAtlas e hp b (hd b hb)).genus = 1)
    (hm : IsRelativelyMinimal E p) :
    ∃ (A : LineCocycle ℂ B B) (φ : A.moduleSheaf ≅
        (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
      (Q : Function.locallyFinsupp B ℚ),
      (∀ b, HasProportionalFibreAt hp (evaluationHom hp φ.hom) b (Q b)) ∧
      (∀ x, p x ∉ S → (evaluationHom hp φ.hom).val x ≠ 0) ∧
      (∀ b ∉ S, Q b = 0) ∧
      (∀ (b : B) (D : IsCompactDivisor (fibreDivisorSection hp b))
        [Fintype ↥(divisorComponents (fibreDivisorSection hp b))],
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
      ∀ y : ↥(i ⁻¹' {x}), sectionGerm t y.val - u x y = fibrePullback h.holomorphic x a y :=
  h.exists_section_mod_fibrePullback d hr K hz u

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

noncomputable section MultipleFibreExtension

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hc : ∀ z, IsConnected (p ⁻¹' {z}))

open CurveDivisor

variable (D : IsCompactDivisor (fibreDivisorSection hp b))
  [Fintype ↥(divisorComponents (fibreDivisorSection hp b))] (d : finrank ℂ E = 2)

variable [CompactSpace X] (hmin : IsRelativelyMinimal E p)
  (hk : D.degree d (canonicalLine E X) = 0) (hm : 1 < D.multiplicity)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y] [CompactSpace Y] {i : Y → X}
  (hi : IsCurveNormalization E (p ⁻¹' {b}) i)


example : Subsingleton (moduleCohomology (divisorModule D.primitiveSection D.primitiveLine) 1) :=
  D.subsingleton_normal_one hp b hc d hk hm

example (x : X) : holomorphicGerms.ExtendsEqualValues hi.holomorphic x :=
  D.extendsEqualValues_of_multiple hp b hc d hmin hk hm hi x

end MultipleFibreExtension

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

noncomputable section MultipleFibreNodes

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hc : ∀ z, IsConnected (p ⁻¹' {z}))

open CurveDivisor

variable (D : IsCompactDivisor (fibreDivisorSection hp b))
  [Fintype ↥(divisorComponents (fibreDivisorSection hp b))] (d : finrank ℂ E = 2)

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
    (hg : (regularFibreAtlas e hp c hd).genus = 1) {x : X} (hx : p x = b) :
    IsHolomorphicSliceAt ℂ ℂ E (p ⁻¹' {b}) x ∨ IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x :=
  D.smooth_or_node_of_genus_one hp b hc hmin hm e c hd hg hx

end MultipleFibreNodes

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

noncomputable section EllipticFibreCoefficient

open CategoryTheory Function IsManifold
open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  [CompactSpace X] (hc : ∀ z, IsConnected (p ⁻¹' {z}))

open CurveDivisor

variable (D : IsCompactDivisor (fibreDivisorSection hp b))
  [Fintype ↥(divisorComponents (fibreDivisorSection hp b))] (d : finrank ℂ E = 2)
  {κ : Type*} (A : LineCocycle ℂ B κ)
  {n : ℕ} {f : (D.primitiveLine.power n).Hom ((A.pullback hp).homLine (canonicalLine E X))}
  (hf : ∀ x, p x = b → f.val x ≠ 0)
  (hmin : IsRelativelyMinimal E p)

example (hm : 1 < D.multiplicity) :
    Nonempty (divisorStructureModule D.primitiveSection ≅
      divisorModule D.primitiveSection ((canonicalLine E X).tensor D.primitiveLine)) :=
  D.trivial_adjoint_of_multiple_factor hp b hc d A hf hmin hm

example : D.multiplicity ∣ n + 1 :=
  D.multiplicity_dvd_of_fibre_factor hp b hc d A hf hmin

example (hn : n < D.multiplicity) : n + 1 = D.multiplicity :=
  D.coefficient_of_fibre_factor hp b hc d A hf hmin hn

end EllipticFibreCoefficient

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

example (hg : ∀ b, ∀ hb : b ∉ S, (regularFibreAtlas e hp b (hd b hb)).genus = 1)
    (hm : IsRelativelyMinimal E p) :
    ∃ (A : LineCocycle ℂ B B) (φ : A.moduleSheaf ≅
        (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
      (Q : Function.locallyFinsupp B ℚ),
      (∀ b, HasProportionalFibreAt hp (evaluationHom hp φ.hom) b (Q b)) ∧
      (∀ x, p x ∉ S → (evaluationHom hp φ.hom).val x ≠ 0) ∧
      (∀ b ∉ S, Q b = 0) ∧
      (∀ (b : B) (D : IsCompactDivisor (fibreDivisorSection hp b))
        [Fintype ↥(divisorComponents (fibreDivisorSection hp b))],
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

example (hs : Surjective p) : fibreMultiplicity hp hs c = 1 :=
  fibreMultiplicity_regular hp hs e c hd

example (hs : Surjective p) : (multipleFibreValues hp hs).Finite :=
  finite_multipleFibreValues hp hs

example (hs : Surjective p) (b : B) :
    0 < multipleFibreCorrection hp hs b ↔ 1 < fibreMultiplicity hp hs b :=
  multipleFibreCorrection_pos_iff hp hs b

example (hs : Surjective p) (x : X) :
    (multipleFibreSection hp hs).val x = 0 ↔ 1 < fibreMultiplicity hp hs (p x) :=
  multipleFibreSection_zero_iff hp hs x

example (hs : Surjective p) (b : B) :
    ∃ f : ((line (point b)).pullback hp).Iso
      ((primitiveFibreLine hp hs b).power (fibreMultiplicity hp hs b)),
      f.sectionsEquiv (fibreDivisorSection hp b) =
        (primitiveFibreLine hp hs b).powSection (primitiveFibreSection hp hs b)
          (fibreMultiplicity hp hs b) :=
  primitiveFibreLine_power hp hs b

include hc in
example (b : B) (hb : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    (regularFibreAtlas e hp b hb).genus = (regularFibreAtlas e hp c hd).genus :=
  genus_regularFibre_eq hp b e c hd hc hb

include hc in
example (hg : (regularFibreAtlas e hp c hd).genus = 1) (hm : IsRelativelyMinimal E p) :
    ∃ (hs : Surjective p) (A : LineCocycle ℂ B B) (φ : A.moduleSheaf ≅
        (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
      (ψ : ((A.pullback hp).tensor (multipleFibreLine hp hs)).Iso (canonicalLine E X)),
      ψ.toHomLine.sectionsEquiv (multipleFibreSection hp hs) = evaluationHom hp φ.hom ∧
      ∀ k : ℕ, plurigenus E X k =
        finrank ℂ (roundedLine A (multipleFibreCorrection hp hs) k).sections := by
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

variable (hq : let A := regularFibreAtlas e hp a hd
      letI := A.chartedSpace
      Module.finrank ℂ (holomorphicCohomology F ↥(p ⁻¹' {a}) 1) ≤ 1)

include hq hd ha in
example (hb : bettiNumber X 2 = 0) (b : RiemannSphere)
    (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b})) (O : Opens RiemannSphere) (ho : b ∈ O) :
    ∃ (τ : ℂ) (hτ : 0 < τ.im) (W : Opens RiemannSphere), b ∈ W ∧ W ≤ O ∧
      ∃ (f : C(↥(fibreTube hp.continuous W),
          AddAction.orbitRel.Quotient (normalizedPeriodPair hτ).lattice ℂ))
        (D : RootPresentation E (fun x : fibreTube hp.continuous W ↦ curveParameter b (p x.val))),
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
    let A := regularFibreAtlas e hp a hd
    letI := A.chartedSpace
    IsBiellipticSurface F ↥(p ⁻¹' {a}))

include hsurj hF in
example (hb : bettiNumber X 2 = 0) (b : RiemannSphere)
    (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b})) (O : Opens RiemannSphere) (ho : b ∈ O) :
    ∃ (τ : ℂ) (hτ : 0 < τ.im) (W : Opens RiemannSphere), b ∈ W ∧ W ≤ O ∧
      ∃ (f : C(↥(fibreTube hp.continuous W),
          AddAction.orbitRel.Quotient (normalizedPeriodPair hτ).lattice ℂ))
        (D : RootPresentation E (fun x : fibreTube hp.continuous W ↦ curveParameter b (p x.val))),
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
  obtain ⟨b, _, _, hb, h⟩ := unique_reducible_fibre_bielliptic_sphere hp hsurj e hF hb₁ hb₂
  exact ⟨b, hb, fun c hc ↦ by_contra fun hn ↦ hc (h c hn)⟩

end IntegratedReductionExample

namespace CyclicPeriodExample

example {A : Type*} [AddCommGroup A] (w : A →+ ℤ) {u v : A}
    (hv : v ∈ AddSubgroup.closure {u}) (h : w v = w u) (hn : w u ≠ 0) : v = u :=
  eq_of_mem_cyclic_of_period_eq w hv h hn

end CyclicPeriodExample

section FibreFirstBoundaryTests

open CategoryTheory Function IsManifold LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)

example :
    moduleCohomology (divisorStructureModule (fibreDivisorSection hp b)) 1 ≃ₗ[ℂ]
      moduleStalk (higherDirectImage hp (divisorStructureModule (fibreDivisorSection hp b)) 1) b :=
  fibreFirstGermEquiv hp b

variable [PreconnectedSpace X] (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))

include hpr hc in
example : Function.Exact (moduleStalkMap b (fibreIdealFirstMap hp b))
    (firstImageFibreRestriction hp b) :=
  exact_firstImageFibreRestriction hp b hpr hc

example : fibreIdealFirstCokernel hp b ≃ₗ[ℂ] LinearMap.ker (fibreFirstBoundary hp b hpr hc) :=
  fibreIdealCokernelEquiv hp b hpr hc

include hpr hc in
example : Surjective (firstImageFibreRestriction hp b) ↔
    Function.Injective (moduleStalkMap b (fibreIdealSecondMap hp b)) :=
  surjective_firstImageFibreRestriction_iff hp b hpr hc

variable [T2Space X] (d : finrank ℂ E = 2)

include hpr hc d in
example : Mono (fibreIdealFirstMap hp b) :=
  mono_fibreIdealFirstMap hp b hpr hc d

include hpr hc d in
example (y : B) (hy : y ≠ b) : Bijective (moduleStalkMap y (fibreIdealFirstMap hp b)) :=
  bijective_fibreIdealFirstMap_off hp b hpr hc d y hy

variable [CompactSpace X] [CompactSpace B] [ConnectedSpace B] (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (c : B) (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))

include hc in
example : finrank ℂ (fibreIdealFirstCokernel hp b) +
    finrank ℂ (LinearMap.ker (moduleStalkMap b (fibreIdealSecondMap hp b))) =
      (regularFibreAtlas e hp c hd).genus :=
  finrank_fibreIdealFirstCokernel_add_ker_eq_genus hp b hc e c hd

include hc in
example (hg : (regularFibreAtlas e hp c hd).genus = 1) :
    finrank ℂ (fibreIdealFirstCokernel hp b) ≤ 1 ∧
      (finrank ℂ (fibreIdealFirstCokernel hp b) = 1 ↔
        Surjective (firstImageFibreRestriction hp b)) :=
  finrank_fibreIdealFirstCokernel_of_genus_one hp b hc e c hd hg

end FibreFirstBoundaryTests

section SecondImageTests

open CategoryTheory CategoryTheory.Limits Function IsManifold LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)} (b : B)

example (hs : ∀ x, p x ≠ b → Subsingleton (moduleStalk A x)) :
    moduleCohomology A 2 ≃ₗ[ℂ] moduleStalk (higherDirectImage hp A 2) b :=
  secondImageGermEquivOfFibre hp hs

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
example : IsZero (higherDirectImage hp (divisorStructureModule (fibreDivisorSection hp b)) 2) :=
  isZero_secondImage_fibreQuotient hp b hpr hc d

include hpr hc d in
example (y : B) : Surjective (moduleStalkMap y (fibreIdealSecondMap hp b)) :=
  surjective_fibreIdealSecondMap hp b hpr hc d y

include hpr hc d in
example : Epi (fibreIdealSecondMap hp b) :=
  epi_fibreIdealSecondMap hp b hpr hc d

end SecondImageTests

section FibreImageParameterTests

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
    restrict D (higherDirectImage hp (fibreIdealModule hp b) q)) := by
  exact ⟨(exists_fibreImageEquation hp b i q).choose⟩

example (q : ℕ) :
    ∃ e : restrict D (holomorphicHigherDirectImage hp q) ≅
        restrict D (higherDirectImage hp (fibreIdealModule hp b) q),
      e.hom ≫ (resF D _).map (fibreIdealMap hp b q) =
        (localScalar (fibreParameter b i)).app (restrict D (holomorphicHigherDirectImage hp q)) :=
  exists_fibreImageEquation hp b i q

example (q : ℕ) :
    ∃ σ : moduleStalk (holomorphicHigherDirectImage hp q) b →
        moduleStalk (higherDirectImage hp (fibreIdealModule hp b) q) b,
      Bijective σ ∧
        ∀ v, moduleStalkMap b (fibreIdealMap hp b q) (σ v) = ofOpen ℂ hb (fibreParameter b i) • v :=
  exists_bijective_fibreIdealStalkMap hp b i hb q

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [PreconnectedSpace X]
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z})) (d : finrank ℂ E = 2)

include hpr hc d in
example : Injective (fun v : moduleStalk (holomorphicFirstDirectImage hp) b ↦
    ofOpen ℂ hb (fibreParameter b i) • v) :=
  injective_smul_fibreParameter_first hp b i hpr hc d hb

include hpr hc d in
example : Surjective (fun v : moduleStalk (holomorphicHigherDirectImage hp 2) b ↦
    ofOpen ℂ hb (fibreParameter b i) • v) :=
  surjective_smul_fibreParameter_second hp b i hpr hc d hb

end FibreImageParameterTests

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

example : fibreFirstBoundary hp b hpr hc = 0 :=
  fibreFirstBoundary_eq_zero hp b hpr hc d

example : Surjective (firstImageFibreRestriction hp b) :=
  surjective_firstImageFibreRestriction hp b hpr hc d

example : moduleFibre (holomorphicFirstDirectImage hp) b ≃ₗ[ℂ]
    moduleCohomology (divisorStructureModule (fibreDivisorSection hp b)) 1 :=
  firstImageBaseChange hp b hpr hc d

example (v : moduleStalk (holomorphicFirstDirectImage hp) b) :
    firstImageBaseChange hp b hpr hc d (moduleFibreMap _ b v) =
      firstImageFibreRestriction hp b v :=
  firstImageBaseChange_apply hp b hpr hc d v

example : Injective (fun v : moduleStalk (holomorphicFirstDirectImage hp) b ↦
    holomorphicGerms.parameter b • v) :=
  injective_parameter_holomorphicFirstDirectImage hp b hpr hc d

omit hpr d in
example [CompactSpace X] [CompactSpace B] [ConnectedSpace B] (e : E ≃ₗ[ℂ] ℂ × ℂ)
    (c : B) (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    finrank ℂ (moduleFibre (holomorphicFirstDirectImage hp) b) =
      (regularFibreAtlas e hp c hd).genus :=
  finrank_moduleFibre_holomorphicFirstDirectImage hp b hc e c hd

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
    arithmeticGenus (fibreDivisorSection hp b) = arithmeticGenus (fibreDivisorSection hp c) :=
  arithmeticGenus_fibre_eq_of_proper hp b hpr hc d c

variable {D : Opens B} {I : Type} [Fintype I] {s : I → onOpen (holomorphicFirstDirectImage hp) D}
  (hs : IsFreeTuple s) (hb : b ∈ D)

include hs hb in
example : Basis I ℂ (moduleFibre (holomorphicFirstDirectImage hp) b) :=
  hs.fibreBasis hb

include hs hb hpr hc d in
example : Fintype.card I =
    finrank ℂ (moduleCohomology (divisorStructureModule (fibreDivisorSection hp b)) 1) :=
  card_firstImage_freeTuple hp b hpr hc d hb hs

variable [PreconnectedSpace B] (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hconn : IsConnected (p ⁻¹' {c}))

include hpr hconn

example : finrank ℂ (moduleFibre (holomorphicFirstDirectImage hp) b) =
    (regularFibreAtlas e hp c hd).genus :=
  firstImageRank_of_one_regularFibre hp hpr e c hd hconn b

example : arithmeticGenus (fibreDivisorSection hp b) =
    ((regularFibreAtlas e hp c hd).genus : ℤ) :=
  arithmeticGenus_fibre_of_one_regularFibre hp b hpr e c hd hconn

example (hg : (regularFibreAtlas e hp c hd).genus = 1) :
    Nonempty (FrameCover (holomorphicFirstDirectImage hp) B) :=
  nonempty_firstImage_frameCover hp hpr e c hd hconn hg

example (hg : (regularFibreAtlas e hp c hd).genus = 1) :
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
    (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFibreAtlas e hp c hd).genus = 1) :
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
    (h : IsConnected (p ⁻¹' {c})) (hg : (regularFibreAtlas e hp c hd).genus = 1) :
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

section FibreImageCohomologyTests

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
  imageGermEquivOfFibre hp hs q

end FibreImageCohomologyTests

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
    (h : IsConnected (p ⁻¹' {c})) (hg : (regularFibreAtlas e hp c hd).genus = 1) :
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
    (fibreOneForm e hp hi hc hdi hdp η).val x * v.val y /
        sectionDifferential (L.pullbackSections hi s) x 1 =
      (residueForm e s hj hz hdj hds η v).val y / modelDifferential ℂ ℂ (p ∘ j) y 1 :=
  fibre_residue_eq_horizontal e hp hi hc hdi hdp s hj hz hdj hds η v hxy ht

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

variable [Fintype ↥(q ⁻¹' {b})] (A : FibrePowerCharts q b)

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

example (U : Opens B) (η : (canonicalLine ℂ D).sectionsOn (fibreTube hq.continuous U)) :
    (show (canonicalLine ℂ B).sectionsOn U from
      (differentialTraceHom hq hc hf).val.app (op U) η) = differentialTraceOn hq hc hf U η :=
  differentialTraceHom_app hq hc hf U η

example {U V : Opens B} (h : U ≤ V)
    (η : (canonicalLine ℂ D).sectionsOn (fibreTube hq.continuous V)) :
    differentialTraceOn hq hc hf U ((canonicalLine ℂ D).restrictSections
      (show fibreTube hq.continuous U ≤ fibreTube hq.continuous V from fun _ hy ↦ h hy) η) =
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
variable (U : Opens B) (ξ : (canonicalLine E M).sectionsOn (fibreTube hp.continuous U))
  (v : (L.pullback hj).sectionsOn (fibreTube (hp.comp hj).continuous U))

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
      ((canonicalLine E M).toOpen (fibreTube hp.continuous U) η)
      ((L.pullback hj).toOpen (fibreTube (hp.comp hj).continuous U) w) =
    (canonicalLine ℂ B).toOpen U (residueTrace e hp s hj hz hdj hds hcl hf η w) :=
  residueTraceOn_toOpen e hp s hj hz hdj hds hcl hf U η w

example :
    (show (canonicalLine ℂ B).sectionsOn U from
      (residueTraceHom e hp s hj hz hdj hds hcl hf η).val.app (op U) v) =
    residueTraceOn e hp s hj hz hdj hds hcl hf U
      ((canonicalLine E M).toOpen (fibreTube hp.continuous U) η) v :=
  residueTraceHom_app e hp s hj hz hdj hds hcl hf η U v

variable [T2Space M] (hpr : IsProperMap p) (hjj : Injective j)
  (hs : ∀ x, s.val x = 0 → x ∈ range j)
include hpr hjj hs

example (u : L.sectionsOn (fibreTube hp.continuous U)) :
    residueTraceOn e hp s hj hz hdj hds hcl hf U ξ
      (L.pullbackOn hj (fibreTube hp.continuous U) u) = 0 :=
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

include e he hd in
example : (hs.principalPartsSequence hj).ShortExact :=
  hs.shortExact_principalPartsSequence hj e he hd

example {U : Opens M} (g : HolomorphicFunction E U) (x : U) :
    ((principalPartsInclusion s).val.app (op U) g : L.sectionsOn U).val x =
      s.val x.val * g x :=
  principalPartsInclusion_apply s g x

example : Mono (principalPartsImage hj hs e he hd hp) :=
  mono_principalPartsImage hj hs e he hd hp

example : Epi (principalPartsBoundary hj hs e he hd hp) ↔
    higherDirectImageMap hp 1 (principalPartsInclusion s) = 0 :=
  epi_principalPartsBoundary_iff hj hs e he hd hp

example (hz : IsZero (higherDirectImage hp L.moduleSheaf 1)) :
    Epi (principalPartsBoundary hj hs e he hd hp) :=
  epi_principalPartsBoundary hj hs e he hd hp hz

variable [T2Space M] (hgen : Epi (principalPartsBoundary hj hs e he hd hp))

example (b : B) {u v : moduleStalk ((holomorphicPushforward hp).obj
    ((holomorphicPushforward hj).obj (L.pullback hj).moduleSheaf)) b}
    (h : moduleStalkMap b (principalPartsBoundary hj hs e he hd hp) u =
      moduleStalkMap b (principalPartsBoundary hj hs e he hd hp) v) :
    moduleStalkMap b (principalPartsTrace hj hs e he hd hp hpr hf η) u =
      moduleStalkMap b (principalPartsTrace hj hs e he hd hp hpr hf η) v :=
  principalPartsTrace_congr hj hs e he hd hp hpr hf η b h

example : principalPartsBoundary hj hs e he hd hp ≫
    firstImageResidue hj hs e he hd hp hpr hf η hgen = principalPartsTrace hj hs e he hd hp hpr hf η :=
  principalPartsBoundary_comp_firstImageResidue hj hs e he hd hp hpr hf η hgen

include hgen in
example (b : B) (u : moduleStalk (holomorphicFirstDirectImage hp) b) :
    ∃ (U : Opens B) (hb : b ∈ U)
      (v : (L.pullback hj).sectionsOn (fibreTube (hp.comp hj).continuous U)),
      moduleStalkMap b (principalPartsBoundary hj hs e he hd hp) (moduleGerm _ hb v) = u :=
  exists_principalParts_of_epi hj hs e he hd hp b hgen u

variable {κ : Type*} {R : LineCocycle ℂ B κ} (φ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)

include φ in
example : IsIso (firstImageResidue hj hs e he hd hp hpr hf η hgen) ↔
    ∀ b : B, ∃ (U : Opens B) (hb : b ∈ U)
      (v : (L.pullback hj).sectionsOn (fibreTube (hp.comp hj).continuous U)),
        (show (canonicalLine ℂ B).sectionsOn U from
          (principalPartsTrace hj hs e he hd hp hpr hf η).val.app (op U) v).val ⟨b,hb⟩ ≠ 0 :=
  isIso_firstImageResidue_iff hj hs e he hd hp hpr hf η hgen φ

include φ hgen in
example (ht : ∀ b : B, ∃ (U : Opens B) (hb : b ∈ U)
      (v : (L.pullback hj).sectionsOn (fibreTube (hp.comp hj).continuous U)),
        (show (canonicalLine ℂ B).sectionsOn U from
          (principalPartsTrace hj hs e he hd hp hpr hf η).val.app (op U) v).val ⟨b,hb⟩ ≠ 0) :
    ∃! ψ : holomorphicFirstDirectImage hp ≅ (canonicalLine ℂ B).moduleSheaf,
      principalPartsBoundary hj hs e he hd hp ≫ ψ.hom =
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
example (A : FibrePowerCharts q b) (g : ↥(q ⁻¹' {b}) → ℂ → ℂ) (hg : ∀ i, AnalyticAt ℂ (g i) 0) :
    ∃ (U : Opens B) (_ : b ∈ U) (v : L.sectionsOn (fibreTube hq.continuous U)),
      ∀ i : ↥(q ⁻¹' {b}), (L.openCoeff v (L.indexAt i.val) ∘ (A.chart i).symm)
        =ᶠ[𝓝 (0 : ℂ)] g i :=
  exists_openCoeff_powerChart hq hc hf A L g hg

example {x : D} (hx : q x = b)
    (hlt : (L.homLine (canonicalLine ℂ D)).vanishingOrder a x < localMultiplicity q x) :
    ∃ (U : Opens B) (hb : b ∈ U) (v : L.sectionsOn (fibreTube hq.continuous U)),
      (differentialTraceOn hq hc hf U (a.mapOn _ v)).val ⟨b,hb⟩ = 1 :=
  exists_differentialTraceOn_eq_one hq hc hf a hx hlt

example (h : ∀ x, q x = b → localMultiplicity q x ≤ (L.homLine (canonicalLine ℂ D)).vanishingOrder a x)
    {U : Opens B} (hb : b ∈ U) (v : L.sectionsOn (fibreTube hq.continuous U)) :
    (differentialTraceOn hq hc hf U (a.mapOn _ v)).val ⟨b,hb⟩ = 0 :=
  differentialTraceOn_eq_zero_of_le hq hc hf a h hb v

example :
    (∃ (U : Opens B) (hb : b ∈ U) (v : L.sectionsOn (fibreTube hq.continuous U)),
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
      (v : (L.pullback hj).sectionsOn (fibreTube (hp.comp hj).continuous U)),
        (show (canonicalLine ℂ B).sectionsOn U from
          (principalPartsTrace hj hs e he hd hp hpr hf η).val.app (op U) v).val ⟨b,hb⟩ ≠ 0) ↔
    ∃ x, (p ∘ j) x = b ∧
      ¬ ∃ g : D → ℂ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g x ∧ ∀ᶠ y in 𝓝 x,
        (canonicalLine E M).coeff η.val (j x) (j y) = g y * curveParameter b (p (j y)) :=
  exists_principalPartsTrace_ne_zero_iff_not_divisible hj hs e he hd hp hpr hf η b

variable [T2Space M] {κ : Type*} {R : LineCocycle ℂ B κ}
  (φ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)

include φ in
example (hgen : Epi (principalPartsBoundary hj hs e he hd hp)) :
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
      principalPartsBoundary hj hs e he hd hp ≫ ψ.hom =
        principalPartsTrace hj hs e he hd hp hpr hf η :=
  existsUnique_firstImageResidue_of_order hj hs e he hd hp hpr hf η φ hv ht

end TraceUnitTests

section FibreLineTests

open CategoryTheory Limits LineCocycle Function TopologicalSpace
open scoped Topology

variable {E X B : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B) (K : LineCocycle E X ι)
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] (hpr : IsProperMap p)
  (hd : Dense {x | (fibreDivisorSection hp b).val x ≠ 0})

omit [T2Space X] in
include hd in
example (q : ℕ) :
    LinearMap.ker (fibreLineRestriction hp b K q) =
      moduleFibreKernel (higherDirectImage hp K.moduleSheaf q) b :=
  ker_fibreLineRestriction hp b K hd q

include hd hpr in
example (hv : Subsingleton (moduleCohomology (divisorModule (fibreDivisorSection hp b) K) 1)) :
    ∀ᶠ y in 𝓝 b, Subsingleton (moduleStalk (higherDirectImage hp K.moduleSheaf 1) y) :=
  eventually_subsingleton_imageStalk_of_subsingleton_fibreLine hp b K hd hpr 1 hv

example (hv : Subsingleton (moduleCohomology (divisorModule (fibreDivisorSection hp b) K) 1))
    (v : moduleStalk (higherDirectImage hp K.moduleSheaf 0) b) :
    fibreLineBaseChangeOfVanishing hp b K hd hpr 0 hv (moduleFibreMap _ b v) =
      fibreLineRestriction hp b K 0 v :=
  fibreLineBaseChangeOfVanishing_apply hp b K hd hpr 0 hv v

variable (d : finrank ℂ E = 2)

example : moduleFibre (higherDirectImage hp K.moduleSheaf 1) b ≃ₗ[ℂ]
    moduleCohomology (divisorModule (fibreDivisorSection hp b) K) 1 :=
  surfaceLineBaseChange hp b K hd hpr d 1 (by decide)

include d hpr hd in
example : Subsingleton (moduleStalk (higherDirectImage hp K.moduleSheaf 1) b) ↔
    Subsingleton (moduleCohomology (divisorModule (fibreDivisorSection hp b) K) 1) :=
  subsingleton_lineImageStalk_surface_iff hp b K hd hpr d 1 (by decide)

include d hpr in
example (hc : ∀ y, Dense {x | (fibreDivisorSection hp y).val x ≠ 0}) :
    IsZero (higherDirectImage hp K.moduleSheaf 2) :=
  isZero_higherDirectImage_line_surface hp K hpr d hc 2 (by decide)

include d hpr in
example (hc : ∀ y, Dense {x | (fibreDivisorSection hp y).val x ≠ 0}) :
    IsOpen {y | Subsingleton (moduleCohomology (divisorModule (fibreDivisorSection hp y) K) 1)} :=
  isOpen_subsingleton_surfaceFibreLine hp K hc hpr d 1 (by decide)

end FibreLineTests

section FibreResidueTests

open Function TopologicalSpace LineCocycle LineCocycle.IsDefiningSection
open scoped Topology
open CategoryTheory Limits Opposite TauCeti.RiemannSurface

variable {E : Type} {ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {L : LineCocycle E M ι} {s : L.sections}
  {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D]
  {j : D → M} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hs : IsDefiningSection s (range j))
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (he : Topology.IsClosedEmbedding j)
  (hd : ∀ y, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (hf : ∀ b, ((p ∘ j) ⁻¹' {b}).Finite)
  (η : (canonicalLine E M).sections)

variable [T2Space M]
  (hc : ∀ b, Dense {x | (fibreDivisorSection hp b).val x ≠ 0})
  (hv : ∀ b, Subsingleton (moduleCohomology (divisorModule (fibreDivisorSection hp b) L) 1))

omit [T2Space D] in
include hpr hc hv in
example (b : B) (u : moduleStalk (holomorphicFirstDirectImage hp) b) :
    ∃ (U : Opens B) (hb : b ∈ U)
      (v : (L.pullback hj).sectionsOn (fibreTube (hp.comp hj).continuous U)),
      moduleStalkMap b (principalPartsBoundary hj hs e he hd hp) (moduleGerm _ hb v) = u :=
  exists_principalParts_of_fibre_vanishing hj hs e he hd hp hpr b (hc b) (hv b) u

include hc hv in
example {κ : Type*} {R : LineCocycle ℂ B κ} (φ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)
    (ht : ∀ b, ∃ x, (p ∘ j) x = b ∧
      ((canonicalLine E M).pullback hj).vanishingOrder ((canonicalLine E M).pullbackSections hj η) x <
        localMultiplicity (p ∘ j) x) :
    ∃! ψ : holomorphicFirstDirectImage hp ≅ (canonicalLine ℂ B).moduleSheaf,
      principalPartsBoundary hj hs e he hd hp ≫ ψ.hom =
        principalPartsTrace hj hs e he hd hp hpr hf η :=
  existsUnique_firstImageResidue_of_fibres hj hs e he hd hp hpr hf η hc hv φ ht

end FibreResidueTests

section BranchJetTests

open Function Module holomorphicGerms LineCocycle

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]

example (b : B) (t : holomorphicGerms ℂ b →ₗ[ℂ] ℂ) :
    ∃ u, t u = 0 ∧ u ∣ parameter b := by
  simpa using exists_dvd_parameter_pow_of_finrank_le t 1 (by simp)

variable [T2Space B] [CompactSpace B] [ConnectedSpace B] {ι : Type*} (L : LineCocycle ℂ B ι)

example (D : Function.locallyFinsupp B ℤ) (hD : 0 ≤ D)
    (hd : 2 * (curveGenus B : ℤ) - 2 + CurveDivisor.degree D < L.degree)
    (u : ∀ b : B, holomorphicGerms ℂ b) :
    ∃ t : L.sections, ∀ b, parameter b ^ (D b).toNat ∣ sectionGerm t b - u b :=
  L.exists_section_mod_parameter_pow D hD hd u

example {t : L.sections} (ht : t ≠ 0) {n : ℕ} {x : Fin n → B} (hi : Injective x)
    (hz : ∀ j, t.val (x j) = 0) : (n : ℤ) ≤ L.degree :=
  card_le_degree_of_distinct_zeros ht hi hz

end BranchJetTests

section NormalizationVanishingTests

open Module LineCocycle holomorphicGerms

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set X} {i : B → X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B]
  (h : IsCurveNormalization E S i) (d : finrank ℂ E = 2)
  (ha : IsAnalyticHypersurface E S)

include d ha in
example (x : X) (v : ∀ a : ↥(i ⁻¹' {x}), holomorphicGerms ℂ a.val)
    (hv : ∀ a, parameter a.val ^ (h.delta x + h.delta x * h.delta x) ∣ v a) :
    v ∈ Set.range (fibrePullback h.holomorphic x) := by
  apply h.mem_range_fibrePullback_of_jet d ha x v
  intro a
  rw [h.branchJetDivisor_toNat,show i a.val = x from a.property]
  exact hv a

variable [ConnectedSpace B] {ι κ : Type*} {L : LineCocycle E X ι}
  {s : L.sections} (K : LineCocycle E X κ)

example (hr : L.IsReducedSection s S)
    (hd : 2 * (curveGenus B : ℤ) - 2 +
      CurveDivisor.degree (h.branchJetDivisor d hr.isAnalyticHypersurface) <
      (K.pullback h.holomorphic).degree) :
    Subsingleton (moduleCohomology (divisorModule s K) 1) :=
  h.subsingleton_cohomology_one_of_degree d K hr hd

variable (D : IsCompactDivisor s)

example : ∃ n : ℤ, ∀ {ν : Type} (A : LineCocycle E X ν),
    (∀ j, n < A.degreeOnCurve (D.normalization j d).holomorphic) →
    Subsingleton (moduleCohomology (divisorModule s A) 1) :=
  D.exists_bound_cohomology_one d

include D d in
example : ∃ n : ℕ, 0 < n ∧ ∀ {ν : Type} {A : LineCocycle E X ν} (t : A.sections),
    (commonZeros s t).Finite →
    (∀ j : ↥(divisorComponents s), ∃ x : Fin n → X, Function.Injective x ∧
      ∀ r, x r ∈ j.val ∧ t.val (x r) = 0) →
    Subsingleton (moduleCohomology (divisorModule s A) 1) :=
  D.exists_point_bound_cohomology_one d

end NormalizationVanishingTests

section HorizontalPointTests

open Function
open scoped Topology
open CategoryTheory Limits LineCocycle LineCocycle.IsDefiningSection

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B) (hpr : IsProperMap p)
  (hc : Dense {x | (fibreDivisorSection hp b).val x ≠ 0})
  (e : E ≃ₗ[ℂ] ℂ × ℂ)

include hpr hc in
example : ∃ n : ℕ, 0 < n ∧ ∀ {ι : Type} {L : LineCocycle E X ι} {s : L.sections}
      {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
      {j : D → X} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hs : IsDefiningSection s (range j))
      (he : Topology.IsClosedEmbedding j)
      (hd : ∀ y, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y)),
      ((p ∘ j) ⁻¹' {b}).Finite →
      (∀ C : ↥(divisorComponents (fibreDivisorSection hp b)),
        ∃ x : Fin n → X, Injective x ∧ ∀ r, x r ∈ C.val ∧ x r ∈ range j) →
      ∀ᶠ z in 𝓝 b, Surjective (moduleStalkMap z (principalPartsBoundary hj hs e he hd hp)) :=
  exists_point_bound_principalPartsBoundary hp b hpr hc e

end HorizontalPointTests

section HorizontalBoxTests

open Function Filter TopologicalSpace
open scoped Topology Function

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}
  (H : HorizontalBox E p b x) {w : ℂ} (hw : w ∈ H.parameters)

example {W : Set X} (h : IsHolomorphicSliceAt ℂ ℂ E (p ⁻¹' {b}) x)
    (hp : ContinuousAt p x) (hx : p x = b) (hW : W ∈ 𝓝 x) :
    ∃ A : HorizontalBox E p b x, A.patch ⊆ W :=
  h.exists_horizontalBox hp hx hW

example : H.disc (H.chart x).1 ∩ p ⁻¹' {b} = {x} := by
  rw [H.inter_fibre_disc H.centre_mem,H.point_centre]

variable [T2Space X] [T2Space B] [IsManifold 𝓘(ℂ) ∞ B]
  [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (e : E ≃ₗ[ℂ] ℂ × ℂ) (U : Opens B)

include hw hp in
example (y : B) : (H.disc w ∩ p ⁻¹' {y}).Finite :=
  H.finite_inter_fibre_disc hp hw y

include hw e in
example : IsSmoothHypersurface ℂ E (H.discOn hp.continuous (H.baseOpen hp.continuous) w) :=
  H.smooth_discOn hp.continuous _ hw le_rfl e

example {D : Set X} (h : IsSmoothHorizontalCurve E p D) (y : U) :
    (((tubeProjection hp.continuous U) ∘
      (Subtype.val : ↥((Subtype.val : fibreTube hp.continuous U → X) ⁻¹' D) → _)) ⁻¹' {y}).Finite :=
  (h.onTube hp.continuous U).finite_preimage y

variable {ι : Type} [Finite ι] {a : ι → X} (A : ∀ i, HorizontalBox E p b (a i))

example : ∃ V : Opens B, b ∈ V ∧ ∀ i, V ≤ (A i).baseOpen hp.continuous :=
  HorizontalBox.exists_baseOpen A hp.continuous

include e in
example (hd : Pairwise (Disjoint on fun i ↦ (A i).patch)) (hb : b ∈ U)
    (hU : ∀ i, U ≤ (A i).baseOpen hp.continuous) (n : ℕ) :
    ∃ D : Set (fibreTube hp.continuous U), IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D ∧
      ∀ i, (A i).discOn hp.continuous U ((A i).chart (a i)).1 ⊆ D ∧
        ∃ f : Fin n → fibreTube hp.continuous U, Injective f ∧
          ∀ r, p (f r).val = b ∧ (f r).val ∈ (A i).patch ∧ f r ∈ D := by
  obtain ⟨D,hD,_,h⟩ := HorizontalBox.exists_curve_of_disjoint A hd hp e U hb hU n
  exact ⟨D,hD,h⟩

end HorizontalBoxTests

section MarkedHorizontalTests

open Filter Function LineCocycle TopologicalSpace
open scoped Topology

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

variable [T2Space B] [IsManifold 𝓘(ℂ) ∞ B]
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hc : Dense {x | (fibreDivisorSection hp b).val x ≠ 0})
  [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (hpr : IsProperMap p)
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (hr : x ∈ hypersurfaceRegularLocus E (p ⁻¹' {b}))
  {Z : Set X} (hz : IsClosed Z) (hf : (Z ∩ p ⁻¹' {b}).Finite) (hx : x ∉ Z)

example {S : Set X} (ha : IsAnalyticHypersurface E S) (hk : IsCompact S)
    {U : Opens X} (hu : S ⊆ U) :
    analyticComponents E ((Subtype.val : U → X) ⁻¹' S) =
      range (fun C : ↥(analyticComponents E S) ↦ (Subtype.val : U → X) ⁻¹' C.val) :=
  ha.analyticComponents_onOpen hk hu

example {S C : Set X} (ha : IsAnalyticHypersurface E S) (hi : C ∈ analyticComponents E S)
    (d : finrank ℂ E = 2) : (C ∩ hypersurfaceRegularLocus E S).Infinite :=
  ha.infinite_regular_component hi d

include hc in
example {U : Opens B} (hb : b ∈ U) :
    Dense {y | (fibreDivisorSection (contMDiff_tubeProjection hp U) ⟨b,hb⟩).val y ≠ 0} :=
  dense_fibreDivisor_onTube hp hc hb

include hc hpr in
example (d : finrank ℂ E = 2) :
    ∃ n : ℕ, 0 < n ∧ ∀ {D : Set X}, IsSmoothHorizontalCurve E p D →
      (∀ C : ↥(analyticComponents E (p ⁻¹' {b})), ∃ f : Fin n → X,
        Injective f ∧ ∀ r, f r ∈ C.val ∧ f r ∈ D) →
      ∀ {ι : Type} {L : LineCocycle E X ι} {s : L.sections}, IsDefiningSection s D →
        Subsingleton (moduleCohomology (divisorModule (fibreDivisorSection hp b) L) 1) :=
  exists_point_bound_horizontal hp hc hpr d

include hc hpr in
example {D : Set X} (hD : IsSmoothHorizontalCurve E p D)
    (hv : Subsingleton (moduleCohomology
      (divisorModule (fibreDivisorSection hp b) (hD.smooth.line e)) 1)) :
    Surjective (moduleStalkMap b (hD.boundary hp e)) :=
  (hD.eventually_surjective_boundary hp e hpr hc hv).self_of_nhds

include hc hpr hr hz hf hx in
example :
    ∃ (H : HorizontalBox E p b x) (V : Opens B), b ∈ V ∧
      ∀ (U : Opens B) (hb : b ∈ U), U ≤ V →
        ∃ (D : Set (fibreTube hp.continuous U))
          (hD : IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D),
          D ⊆ Subtype.val ⁻¹' Zᶜ ∧ H.discOn hp.continuous U (H.chart x).1 ⊆ D ∧
          Subsingleton (moduleCohomology (divisorModule
            (fibreDivisorSection (contMDiff_tubeProjection hp U) ⟨b,hb⟩) (hD.smooth.line e)) 1) ∧
          ∀ᶠ y in 𝓝 (⟨b,hb⟩ : U),
            Surjective (moduleStalkMap y (hD.boundary (contMDiff_tubeProjection hp U) e)) :=
  exists_marked_principalParts hp hc hpr e hr hz hf hx

include hc hpr hr in
example :
    ∃ (U : Opens B) (hb : b ∈ U) (D : Set (fibreTube hp.continuous U))
        (hD : IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D),
      x ∈ Subtype.val '' D ∧
      Surjective (moduleStalkMap ⟨b,hb⟩ (hD.boundary (contMDiff_tubeProjection hp U) e)) := by
  obtain ⟨H,V,hV,ht⟩ := exists_marked_principalParts hp hc hpr e hr
    isClosed_empty (by simp) (notMem_empty _)
  obtain ⟨D,hD,_,hs,_,h⟩ := ht V hV le_rfl
  have he : p x = b := hr.1
  have hy : x ∈ fibreTube hp.continuous V := show p x ∈ V by rw [he]; exact hV
  refine ⟨V,hV,D,hD,⟨⟨x,hy⟩,hs ?_,rfl⟩,h.self_of_nhds⟩
  change x ∈ H.disc (H.chart x).1
  simpa only [H.point_centre] using H.point_mem_disc (H.chart x).1

end MarkedHorizontalTests

section TransverseDivisionTests

open Function LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  {ι : Type*} {κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections}

variable (D : IsCompactDivisor s) (d : Module.finrank ℂ E = 2)
  {Z : Set X} (hf : (Z ∩ {x | s.val x = 0}).Finite)

include D d hf in
example (hn : ¬ DividesSection s t) :
    ∃ x ∈ hypersurfaceRegularLocus E {y | s.val y = 0}, x ∉ Z ∧
      ∀ c : ℂ → X, c 0 = x → IsTransverseArc E {y | s.val y = 0} c →
        K.orderAlong t c < L.orderAlong s c :=
  D.exists_transverse_order_lt d hf hn

include D d in
example :
    DividesSection s t ↔
      ∀ x ∈ hypersurfaceRegularLocus E {y | s.val y = 0},
        ∃ c : ℂ → X, c 0 = x ∧ IsTransverseArc E {y | s.val y = 0} c ∧
          L.orderAlong s c ≤ K.orderAlong t c := by
  simpa using D.dividesSection_iff_transverse (t := t) d (Z := ∅) (by simp)

end TransverseDivisionTests

section HorizontalTraceTests

open Function Filter TopologicalSpace LineCocycle Opposite
open scoped Topology

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

variable [T2Space B] [IsManifold 𝓘(ℂ) ∞ B]
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hc : Dense {x | (fibreDivisorSection hp b).val x ≠ 0})
  [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (hpr : IsProperMap p)
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {Z : Set X} (hz : IsClosed Z) (hf : (Z ∩ p ⁻¹' {b}).Finite)
  (η : (canonicalLine E X).sections)

example (H : HorizontalBox E p b x) : IsTransverseArc E (p ⁻¹' {b}) H.axis ∧ H.axis 0 = x :=
  ⟨H.axis_transverse,H.axis_zero⟩

example (T : Opens X) :
    (jacobianIso (isLocalDiffeomorph_subtypeVal (𝕜 := ℂ) (E := E) T)).sectionsEquiv
      ((canonicalLine E X).toOpen T η) =
    canonicalOpenEquiv E T ((canonicalLine E X).toOpen T η) :=
  jacobianIso_subtypeVal_sectionsEquiv T _

variable {D : Set X} (hD : IsSmoothHorizontalCurve E p D)

example {u v : moduleStalk (hD.parts hp e) b}
    (h : moduleStalkMap b (hD.boundary hp e) u = moduleStalkMap b (hD.boundary hp e) v) :
    moduleStalkMap b (hD.trace hp e hpr η) u = moduleStalkMap b (hD.trace hp e hpr η) v :=
  hD.trace_congr hp e hpr η b h

example :
    (∃ (U : Opens B) (hb : b ∈ U) (v : (hD.parts hp e).val.obj (op U)),
        (show (canonicalLine ℂ B).sectionsOn U from
          (hD.trace hp e hpr η).val.app (op U) v).val ⟨b,hb⟩ ≠ 0) ↔
      letI := hD.smooth.embeddedAtlas.chartedSpace
      let j := hD.smooth.embeddedAtlas.contMDiff_val
      ∃ y : D, p y.val = b ∧
        ((canonicalLine E X).pullback j).vanishingOrder ((canonicalLine E X).pullbackSections j η) y <
          TauCeti.RiemannSurface.localMultiplicity (p ∘ (Subtype.val : D → X)) y :=
  hD.exists_trace_ne_zero_iff hp e hpr η b

include hc hz hf in
example (hn : ¬ DividesSection (fibreDivisorSection hp b) η) :
    ∃ x ∈ hypersurfaceRegularLocus E (p ⁻¹' {b}), x ∉ Z ∧
      ∃ V : Opens B, b ∈ V ∧
      ∀ (U : Opens B) (hb : b ∈ U), U ≤ V →
        ∃ (D : Set (fibreTube hp.continuous U))
          (hD : IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D),
          D ⊆ Subtype.val ⁻¹' Zᶜ ∧ x ∈ Subtype.val '' D ∧
          (∀ᶠ y in 𝓝 (⟨b,hb⟩ : U),
            Surjective (moduleStalkMap y (hD.boundary (contMDiff_tubeProjection hp U) e))) ∧
          let f := contMDiff_tubeProjection hp U
          let g := isProperMap_tubeProjection hp.continuous hpr U
          let T := fibreTube hp.continuous U
          let ηU := canonicalOpenEquiv E T ((canonicalLine E X).toOpen T η)
          ∃ (W : Opens U) (hw : (⟨b,hb⟩ : U) ∈ W) (v : (hD.parts f e).val.obj (op W)),
            (show (canonicalLine ℂ U).sectionsOn W from
              (hD.trace f e g ηU).val.app (op W) v).val ⟨⟨b,hb⟩,hw⟩ ≠ 0 :=
  exists_generating_horizontal_trace hp hc hpr e hz hf η hn

end HorizontalTraceTests

section EvaluationTraceTests

open Function Filter TopologicalSpace LineCocycle CategoryTheory Opposite holomorphicGerms
open scoped Topology

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

variable [T2Space B] [IsManifold 𝓘(ℂ) ∞ B]
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hc : Dense {x | (fibreDivisorSection hp b).val x ≠ 0})
  [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (hpr : IsProperMap p)
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {Z : Set X} (hz : IsClosed Z) (hf : (Z ∩ p ⁻¹' {b}).Finite)
  {ι : Type*} {A : LineCocycle ℂ B ι}
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)

example : ¬ DividesSection (fibreDivisorSection hp b) (evaluationHom hp φ.hom) :=
  not_divides_evaluationHom hp φ b

variable {U : Opens B} {s : A.sectionsOn U} (hs : ∀ y, s.val y ≠ 0)

example : (evaluationFrameIso hp hs (canonicalLine E X)).sectionsEquiv
    (((A.pullback hp).homLine (canonicalLine E X)).toOpen
      (fibreTube hp.continuous U) (evaluationHom hp φ.hom)) = directApp hp φ.hom U s :=
  evaluationFrameIso_sectionsEquiv hp φ.hom hs

example : (canonicalFrameEvaluation hp hs).sectionsEquiv
    (((A.pullback hp).homLine (canonicalLine E X)).toOpen
      (fibreTube hp.continuous U) (evaluationHom hp φ.hom)) =
    canonicalOpenEquiv E (fibreTube hp.continuous U) (directApp hp φ.hom U s) :=
  canonicalFrameEvaluation_apply hp φ.hom hs

variable {P : SheafOfModules.{0} (holomorphicStructureSheaf ℂ B)}
  (f : P ⟶ A.moduleSheaf)

example : Surjective (moduleStalkMap b f) ↔
    ∃ v : moduleStalk P b, IsUnit (A.stalkEquiv b (moduleStalkMap b f v)) :=
  surjective_stalkMap_iff_exists_unit f b

example (h : Surjective (moduleStalkMap b f)) :
    ∀ᶠ c in 𝓝 b, Surjective (moduleStalkMap c f) :=
  (isOpen_surjective_stalkMap f).eventually_mem h

include hc hz hf in
example :
    ∃ x ∈ hypersurfaceRegularLocus E (p ⁻¹' {b}), x ∉ Z ∧
      ∃ V : Opens B, b ∈ V ∧ V ≤ A.domain (A.indexAt b) ∧
      ∀ (U : Opens B) (hb : b ∈ U), U ≤ V →
        ∃ (D : Set (fibreTube hp.continuous U))
          (hD : IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D),
          D ⊆ Subtype.val ⁻¹' Zᶜ ∧ x ∈ Subtype.val '' D ∧
          ∀ s : A.sectionsOn U, (∀ y, s.val y ≠ 0) →
          let f := contMDiff_tubeProjection hp U
          let g := isProperMap_tubeProjection hp.continuous hpr U
          let T := fibreTube hp.continuous U
          let ηU := canonicalOpenEquiv E T (directApp hp φ.hom U s)
          ∀ᶠ y in 𝓝 (⟨b,hb⟩ : U), Surjective (moduleStalkMap y (hD.boundary f e)) ∧
            Surjective (moduleStalkMap y (hD.trace f e g ηU)) :=
  exists_evaluation_trace_surjections hp hc hpr e hz hf φ

include hc in
example :
    ∃ (V : Opens B) (hb : b ∈ V) (D : Set (fibreTube hp.continuous V))
      (hD : IsSmoothHorizontalCurve E (tubeProjection hp.continuous V) D)
      (r : A.sectionsOn V), (∀ y, r.val y ≠ 0) ∧
      let q := contMDiff_tubeProjection hp V
      let g := isProperMap_tubeProjection hp.continuous hpr V
      let η := canonicalOpenEquiv E (fibreTube hp.continuous V) (directApp hp φ.hom V r)
      Surjective (moduleStalkMap ⟨b,hb⟩ (hD.boundary q e)) ∧
      Surjective (moduleStalkMap ⟨b,hb⟩ (hD.trace q e g η)) := by
  obtain ⟨_,_,_,V,hb,hV,ht⟩ :=
    exists_evaluation_trace_surjections hp hc hpr e isClosed_empty (by simp) φ
  obtain ⟨D,hD,_,_,hm⟩ := ht V hb le_rfl
  exact ⟨V,hb,D,hD,A.localFrame hV,A.localFrame_ne_zero hV,
    (hm _ (A.localFrame_ne_zero hV)).self_of_nhds⟩

end EvaluationTraceTests

section CommonFrameTests

open CategoryTheory TopologicalSpace Function OpenImage Oka.Transfer Oka.Grauert.Locality

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {U : Opens B} {b : B} {P M N : SheafOfModules.{0} (holomorphicStructureSheaf ℂ B)}
  {ι : Type*} {L : LineCocycle ℂ B ι} (f : P ⟶ M) (g : P ⟶ L.moduleSheaf)
  (hb : b ∈ U) {s : HolomorphicModule.onOpen M U} (hs : HolomorphicModule.IsFrame M s)
  (hf : Surjective (moduleStalkMap b f)) (hg : Surjective (moduleStalkMap b g))
  (h : ∀ y ∈ U, ∀ v w, moduleStalkMap y f v = moduleStalkMap y f w →
    moduleStalkMap y g v = moduleStalkMap y g w)

include hs in
example (e : M ≅ N) : HolomorphicModule.IsFrame N (U := U) (action e.hom U s) :=
  isFrame_map_iso e hs

include hb hs hf hg h in
example : ∃ V : Opens B, b ∈ V ∧ V ≤ U ∧ ∃ a : Sec P V,
    HolomorphicModule.IsFrame M (U := V) (action f V a) ∧
    HolomorphicModule.IsFrame L.moduleSheaf (U := V) (action g V a) :=
  exists_simultaneous_frame f g hb hs hf hg (h b hb)

include hb hs hf hg h in
example : ∃ V : Opens B, b ∈ V ∧ V ≤ U ∧ Epi ((resF V _).map f) ∧
    ∃! φ : Oka.Stein.Open.restrict V M ≅ Oka.Stein.Open.restrict V L.moduleSheaf,
      (resF V _).map f ≫ φ.hom = (resF V _).map g :=
  existsUnique_local_factor f g hb hs hf hg h

end CommonFrameTests

section EllipticLocalResidueTests

open Function TopologicalSpace
open CategoryTheory Oka.Grauert.Locality

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [PreconnectedSpace X] (hpr : IsProperMap p)
  [PreconnectedSpace B] (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c}))
  (hg : (regularFibreAtlas e hp c hd).genus = 1)

open LineCocycle HolomorphicModule

include hpr hc hg

variable [Nontrivial B] (b : B) {Z : Set X} (hz : IsClosed Z) (hf : (Z ∩ p ⁻¹' {b}).Finite)
  {ι : Type*} {A : LineCocycle ℂ B ι}
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)

example (U : Opens B) (hU : IsConnected (U : Set B)) :
    Nonempty (FrameCover (holomorphicFirstDirectImage (contMDiff_tubeProjection hp U)) U) :=
  nonempty_firstImage_frameCover_tube hp hpr e c hd hc hg U hU

include hz hf in
example :
    ∃ x ∈ hypersurfaceRegularLocus E (p ⁻¹' {b}), x ∉ Z ∧
      ∃ V : Opens B, b ∈ V ∧ IsConnected (V : Set B) ∧ V ≤ A.domain (A.indexAt b) ∧
      ∀ (U : Opens B) (hb : b ∈ U), IsConnected (U : Set B) → U ≤ V →
        ∃ (D : Set (fibreTube hp.continuous U))
          (hD : IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D),
          D ⊆ Subtype.val ⁻¹' Zᶜ ∧ x ∈ Subtype.val '' D ∧
          ∀ s : A.sectionsOn U, (∀ y, s.val y ≠ 0) →
          let f := contMDiff_tubeProjection hp U
          let g := isProperMap_tubeProjection hp.continuous hpr U
          let T := fibreTube hp.continuous U
          let ηU := canonicalOpenEquiv E T (directApp hp φ.hom U s)
          ∃ W : Opens U, (⟨b,hb⟩ : U) ∈ W ∧ Epi ((resF W _).map (hD.boundary f e)) ∧
            ∃! ψ : Oka.Stein.Open.restrict W (holomorphicFirstDirectImage f) ≅
                Oka.Stein.Open.restrict W (canonicalLine ℂ U).moduleSheaf,
              (resF W _).map (hD.boundary f e) ≫ ψ.hom = (resF W _).map (hD.trace f e g ηU) :=
  exists_elliptic_local_residue hp hpr e c hd hc hg b hz hf φ

example :
    ∃ (V : Opens B) (hb : b ∈ V) (D : Set (fibreTube hp.continuous V))
      (hD : IsSmoothHorizontalCurve E (tubeProjection hp.continuous V) D)
      (r : A.sectionsOn V), (∀ y, r.val y ≠ 0) ∧
      let q := contMDiff_tubeProjection hp V
      let g := isProperMap_tubeProjection hp.continuous hpr V
      let η := canonicalOpenEquiv E (fibreTube hp.continuous V) (directApp hp φ.hom V r)
      ∃ W : Opens V, (⟨b,hb⟩ : V) ∈ W ∧
        ∃! ψ : Oka.Stein.Open.restrict W (holomorphicFirstDirectImage q) ≅
            Oka.Stein.Open.restrict W (canonicalLine ℂ V).moduleSheaf,
          (resF W _).map (hD.boundary q e) ≫ ψ.hom = (resF W _).map (hD.trace q e g η) := by
  obtain ⟨_,_,_,V,hb,hconn,hV,ht⟩ :=
    exists_elliptic_local_residue hp hpr e c hd hc hg b isClosed_empty (by simp) φ
  obtain ⟨D,hD,_,_,hm⟩ := ht V hb hconn le_rfl
  obtain ⟨W,hW,_,h⟩ := hm _ (A.localFrame_ne_zero hV)
  exact ⟨V,hb,D,hD,A.localFrame hV,A.localFrame_ne_zero hV,W,hW,h⟩

end EllipticLocalResidueTests

section BoundaryNaturalityTests

open CategoryTheory CategoryTheory.Limits RightBoundary

variable {C D A B : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
  [Category* D] [Abelian D] [Category* A] [Abelian A] [EnoughInjectives A]
  [Category* B] [Abelian B] {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F]
  {G : A ⥤ B} [G.Additive] [PreservesFiniteLimits G]
  {H : C ⥤ A} [H.Additive] [H.PreservesHomology]
  {K : D ⥤ B} [K.Additive] [K.PreservesHomology]
  (e : F ⋙ K ≅ H ⋙ G) (hi : ∀ X : C, CategoryTheory.Injective (H.obj (Injective.under X)))
  {S T : ShortComplex C} (h : S.ShortExact) (k : T.ShortExact) (φ : S ⟶ T)

example (q : ℕ) :
    rightDerivedδ h F q ≫ (F.rightDerived (q+1)).map φ.τ₁ =
      (F.rightDerived q).map φ.τ₃ ≫ rightDerivedδ k F q :=
  rightDerivedδ_naturality h k φ F q

example :
    rightDerivedBoundary h F ≫ (F.rightDerived 1).map φ.τ₁ =
      F.map φ.τ₃ ≫ rightDerivedBoundary k F :=
  rightDerivedBoundary_naturality h k φ F

example {X Y : C} (a : X ⟶ Y) :
    K.map ((F.rightDerived 1).map a) ≫ (firstIso e hi Y).hom =
      (firstIso e hi X).hom ≫ (G.rightDerived 1).map (H.map a) :=
  firstIso_naturality e hi a

example :
    K.map (rightDerivedBoundary h F) ≫ (firstIso e hi S.X₁).hom =
      e.hom.app S.X₃ ≫ rightDerivedBoundary (map_shortExact h H) G :=
  boundary_firstIso e hi h

example [CategoryTheory.Injective S.X₂] [CategoryTheory.Injective (H.obj S.X₂)] :
    sequenceIso e h = firstIso e hi S.X₁ :=
  unique_firstIso e hi h

example (X : C) (f : K.obj ((F.rightDerived 1).obj X) ⟶ (G.rightDerived 1).obj (H.obj X)) :
    f = (firstNatIso e hi).hom.app X ↔
      K.map (rightDerivedBoundary (shortExact_injectiveSequence X) F) ≫ f =
        e.hom.app (injectiveSequence X).X₃ ≫
          rightDerivedBoundary (map_shortExact (shortExact_injectiveSequence X) H) G :=
  eq_firstIso_hom_iff e hi X f

end BoundaryNaturalityTests

section PrincipalPartsNaturalityTests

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
  {T : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M))}
  (hT : T.ShortExact) (φ : hs.principalPartsSequence hj ⟶ T)

attribute [local instance] preservesFiniteLimits_holomorphicPushforward

example :
    principalPartsBoundary hj hs e he hd hp ≫ higherDirectImageMap hp 1 φ.τ₁ =
      (holomorphicPushforward hp).map φ.τ₃ ≫ rightDerivedBoundary hT (holomorphicPushforward hp) :=
  rightDerivedBoundary_naturality (hs.shortExact_principalPartsSequence hj e he hd) hT φ
    (holomorphicPushforward hp)

end PrincipalPartsNaturalityTests

section HolomorphicOpenTests

open TopologicalSpace CategoryTheory Oka.Transfer Oka.Stein.Open HolomorphicOpen
open scoped Oka.Grauert.Locality

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F Y]
  {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p) (U : Opens Y)

variable (M : SheafOfModules.{0} (holomorphicStructureSheaf E X))

example [CategoryTheory.Injective M] :
    CategoryTheory.Injective ((functor E (fibreTube hp.continuous U)).obj M) :=
  injective_obj _ _ M

example : (functor F U).PreservesHomology := preservesHomology F U

example (V : Opens U) (s : Sec M (fibreTube hp.continuous (up U V))) :
    action ((directIso hp U).hom.app M) V s = rst M (tube_up hp U V).le s :=
  directIso_hom_apply hp U M V s

example {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)} (f : M ⟶ N) :
    (functor F U).map (higherDirectImageMap hp 1 f) ≫ (firstIso hp U N).hom =
      (firstIso hp U M).hom ≫ higherDirectImageMap (contMDiff_tubeProjection hp U) 1
        ((functor E (fibreTube hp.continuous U)).map f) :=
  firstIso_naturality hp U f

local notation "Tube" => fibreTube hp.continuous U
local notation "qTube" => contMDiff_tubeProjection hp U

example : (functor F U).obj (holomorphicFirstDirectImage hp) ≅ holomorphicFirstDirectImage qTube :=
  firstStructureIso hp U

example {ι : Type*} (L : LineCocycle F Y ι) (V : Opens U)
    (s : L.sectionsOn (up U V)) (x : V) :
    (show (L.restrict U).sectionsOn V from action (lineIso L U).hom V s).val x =
      s.val (upEquiv F U V x) :=
  lineIso_hom_apply L U V s x

example [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,F) ∞ Y] (V : Opens U)
    (s : (canonicalLine F Y).sectionsOn (up U V)) (x : V) :
    (show (canonicalLine F U).sectionsOn V from action (canonicalIso F U).hom V s).val x =
      s.val (upEquiv F U V x) :=
  canonicalIso_hom_apply F U V s x

variable {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E X))}
  (h : S.ShortExact)

attribute [local instance] preservesFiniteLimits_holomorphicPushforward HolomorphicOpen.preservesHomology

example :
    (functor F U).map (rightDerivedBoundary h (holomorphicPushforward hp)) ≫
        (firstIso hp U S.X₁).hom =
      (directIso hp U).hom.app S.X₃ ≫
        rightDerivedBoundary (RightBoundary.map_shortExact h (functor E Tube))
          (holomorphicPushforward qTube) :=
  boundary_firstIso hp U h

example (a : S.X₁ ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)) :
    (functor F U).map
        (rightDerivedBoundary h (holomorphicPushforward hp) ≫ higherDirectImageMap hp 1 a) ≫
        (firstStructureIso hp U).hom =
      (directIso hp U).hom.app S.X₃ ≫
        rightDerivedBoundary (RightBoundary.map_shortExact h (functor E Tube))
          (holomorphicPushforward qTube) ≫
          higherDirectImageMap qTube 1 ((functor E Tube).map a ≫ (unitIso E Tube).hom) :=
  boundary_firstStructureIso hp U h a

end HolomorphicOpenTests

section LocalResiduePairingTests

open TopologicalSpace CategoryTheory Oka.Transfer Oka.Stein.Open
open HolomorphicOpen LineCocycle OpenImage
open scoped Oka.Grauert.Locality

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {A R : LineCocycle ℂ B B}
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
  (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)
  {U T : Opens B} {W V : Opens U} {s : A.sectionsOn U} (hs : ∀ y, s.val y ≠ 0)

example (i : T ≤ U) (r : R.sectionsOn T) (b : T) :
    (homOnOfFrame hs i r).val b * s.val (Opens.inclusion i b) = r.val b :=
  homOnOfFrame_mul hs i r b

example (α : Oka.Stein.Open.restrict U A.moduleSheaf ≅ Oka.Stein.Open.restrict U R.moduleSheaf)
    (i : T ≤ U) (t : A.sectionsOn T) (x : T) :
    (show R.sectionsOn T from onSections α.hom i t).val x =
      (isoOfRestrictedModules α).hom.val (Opens.inclusion i x) * t.val x :=
  isoOfRestrictedModules_apply α i t x

variable (ψ : Oka.Stein.Open.restrict W (holomorphicFirstDirectImage
    (contMDiff_tubeProjection hp U)) ≅ Oka.Stein.Open.restrict W (canonicalLine ℂ U).moduleSheaf)

example (x : up U W) : (firstPairing hp ρ hs ψ).val x ≠ 0 :=
  firstPairing_ne_zero hp ρ hs ψ x

example (i : V ≤ W) (r : R.sectionsOn (up U V)) (x : V) :
    (show (canonicalLine ℂ U).sectionsOn V from onSections ψ.hom i
      (action (firstLineIso hp ρ U).hom V r)).val x =
      (firstPairing hp ρ hs ψ).val (upEquiv ℂ U W (Opens.inclusion i x)) *
        s.val x.val * r.val (upEquiv ℂ U V x) :=
  firstPairing_apply hp ρ hs ψ i r x

variable {P : SheafOfModules.{0} (holomorphicStructureSheaf ℂ U)}
  {f : P ⟶ holomorphicFirstDirectImage (contMDiff_tubeProjection hp U)}
  {g : P ⟶ (canonicalLine ℂ U).moduleSheaf}
  (he : Epi ((Oka.Grauert.Locality.resF W _).map f))

example {x : U} (hx : x ∈ W) (ht : x.val ∈ T) (r : R.sectionsOn T) :
    ∃ (V : Opens U) (i : up U V ≤ T), V ≤ W ∧ x ∈ V ∧
      ∃ t : Sec P V, action f V t =
        action (firstLineIso hp ρ U).hom V (R.restrictSections i r) :=
  lift_firstLineIso hp ρ he hx ht r

example (u v : (A.homLine (R.homLine (canonicalLine ℂ B))).sectionsOn (up U W))
    (hu : IsFirstPairing hp ρ s f g u) (hv : IsFirstPairing hp ρ s f g v) : u = v :=
  IsFirstPairing.unique hp ρ hs he hu hv

example (a : LocalResiduePairing hp hpr e φ ρ) :
    Nonempty ((A.restrict (up a.U a.W)).Iso
      ((R.homLine (canonicalLine ℂ B)).restrict (up a.U a.W))) := ⟨⟨a.u,a.ne_zero⟩⟩

example [T2Space B] [PreconnectedSpace X] [PreconnectedSpace B] [Nontrivial B]
    (c : B) (hd : ∀ x, p x = c → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFibreAtlas e hp c hd).genus = 1)
    (b : B) (Z : Set X) (hz : Z.Finite) :
    ∃ a : LocalResiduePairing hp hpr e φ ρ, b ∈ up a.U a.W ∧
      a.D ⊆ Subtype.val ⁻¹' Zᶜ :=
  exists_localResiduePairing hp hpr e φ ρ c hd hc hg b hz.isClosed (hz.inter_of_left _)

end LocalResiduePairingTests

section PrincipalPartResidueSumTests

open CategoryTheory Oka.Transfer TopologicalSpace LineCocycle
open scoped Topology

example : TauCeti.Contour.residue (fun z : ℂ ↦ 5 / z - 2 / z - 1) 0 = 3 := by
  have he := residue_of_sub_quotients (a := 0)
    (k := fun _ ↦ 1) (r := fun _ ↦ 5) (s := fun _ ↦ 2) (t := fun _ ↦ 1)
    (d := id) (e := id) (u := fun z ↦ 5 / z - 2 / z - 1) analyticAt_const
    analyticAt_const analyticAt_const analyticAt_const analyticAt_id analyticAt_id
    (by simp) (by simp) (Filter.Eventually.of_forall fun z _ _ ↦ by simp)
  norm_num at he
  exact he

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {J Q : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {f : SheafOfModules.unit (holomorphicStructureSheaf E X) ⟶ J} [Mono f]
  {g : J ⟶ Q} {h : f ≫ g = 0} (he : (ShortComplex.mk f g h).Exact)

example (x : X) : Function.Injective (moduleStalkMap x f) :=
  injective_moduleStalkMap x f

example {U : Opens X} {x : X} (hx : x ∈ U) (v : HolomorphicFunction E U) :
    stalkEvaluationExtension f x (moduleGerm J hx (action f U v)) = v ⟨x,hx⟩ :=
  stalkEvaluationExtension_germ f hx v

example {x : X} {u v : ∀ y, moduleStalk J y}
    (hu : IsStalkSectionAt u x) (hv : IsStalkSectionAt v x)
    (hh : moduleStalkMap x g (u x) = moduleStalkMap x g (v x)) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞
      (fun y ↦ stalkEvaluationExtension f y (u y) - stalkEvaluationExtension f y (v y)) x :=
  contMDiffAt_stalkEvaluationExtension_sub f he hu hv hh

variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  {q : ∀ y, moduleStalk Q y} {i : C → X} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)

example (z : C) {u d : X → ℂ} {a : ℂ}
    (hp : RepresentsPrincipalPartAt (F := E) f g q id u d a (i z)) :
    RepresentsPrincipalPartAt (F := ℂ) f g q i (u ∘ i) (d ∘ i) a z :=
  hp.comp hi.contMDiffAt

example {z : C} (η : (canonicalLine ℂ C).sections) {u : C → ℂ}
    (hu : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ u z) : (scalarForm η u).HolomorphicAt z :=
  scalarForm_holomorphicAt η hu

example [CompactSpace C] [T2Space C]
    {L K : LineCocycle ℂ C C} {s : L.sections} {t : K.sections} {a b : C → ℂ}
    (ha : RepresentsPrincipalParts f g q i s a) (hb : RepresentsPrincipalParts f g q i t b)
    (S T : Finset C) (hS : ∀ z, z ∈ S ↔ s.val z = 0) (hT : ∀ z, z ∈ T ↔ t.val z = 0)
    (hs : ∀ z ∈ S, sectionDifferential s z 1 ≠ 0)
    (ht : ∀ z ∈ T, sectionDifferential t z 1 ≠ 0)
    (η : (canonicalLine ℂ C).sections) :
    ∑ z ∈ S, η.val z * a z / sectionDifferential s z 1 =
      ∑ z ∈ T, η.val z * b z / sectionDifferential t z 1 :=
  RepresentsPrincipalParts.sum_eq he hi ha hb S T hS hT hs ht η

end PrincipalPartResidueSumTests

section CommonResidueLiftTests

open CategoryTheory CategoryTheory.Limits Oka.Transfer Oka.Stein.Open TopologicalSpace
open StructureResolution LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  {R : LineCocycle ℂ B B} (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)

example : CategoryTheory.Injective (middle E X) := by infer_instance

example : (ShortComplex.mk (StructureResolution.inclusion E X) (StructureResolution.projection E X)
    (cokernel.condition _)).Exact := StructureResolution.exact E X

example : Epi (StructureResolution.boundary hp) := epi_boundary hp

example {V : Opens B} {b : B} (hb : b ∈ V) (r : Sec (holomorphicFirstDirectImage hp) V) :
    ∃ (U : Opens B) (i : U ≤ V), b ∈ U ∧
      ∃ t : Sec (quotient E X) (fibreTube hp.continuous U),
        action (StructureResolution.boundary hp) U t = rst (holomorphicFirstDirectImage hp) i r :=
  StructureResolution.lift hp hb r

example (b : B) :
    ∃ V : Opens B, b ∈ V ∧ ∃ r : R.sectionsOn V, (∀ z, r.val z ≠ 0) ∧
      ∃ t : Sec (quotient E X) (fibreTube hp.continuous V),
        action (StructureResolution.boundary hp) V t = action ρ.hom V r :=
  exists_frame_lift hp ρ b

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space X] {hpr : IsProperMap p} {e : E ≃ₗ[ℂ] ℂ × ℂ}
  {A : LineCocycle ℂ B B}
  {φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf}

example (a : LocalResiduePairing hp hpr e φ ρ) {T : Opens B} {b : B} (hb : b ∈ up a.U a.W)
    (ht : b ∈ T) (r : R.sectionsOn T)
    (w : Sec (quotient E X) (fibreTube hp.continuous T))
    (hw : action (StructureResolution.boundary hp) T w = action ρ.hom T r) :
    let q := contMDiff_tubeProjection hp a.U
    letI := a.horizontal.smooth.embeddedAtlas.chartedSpace
    let jD := a.horizontal.smooth.embeddedAtlas.contMDiff_val
    ∃ V : Opens a.U, b ∈ up a.U V ∧ V ≤ a.W ∧ up a.U V ≤ T ∧
      ∃ t : Sec (a.horizontal.parts q e) V,
        IsLift (principalPartsInclusion (a.horizontal.smooth.canonicalSection e))
          ((a.horizontal.smooth.line e).pullbackUnit jD)
          (V := fibreTube q.continuous V) t (sectionFamily (quotient E X) w) := by
  obtain ⟨V,i,j,hv,t,hl,_⟩ := a.exists_common_lift hb ht r w hw
  exact ⟨V,hv,j,i,t,hl⟩

end CommonResidueLiftTests

section PrincipalPartTraceSumTests

open TopologicalSpace CategoryTheory Oka.Transfer Oka.Stein.Open HolomorphicOpen
open StructureResolution LineCocycle

variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {T : Opens X} {V W : Opens T} {x : T}

example (w : Sec ((HolomorphicOpen.functor E T).obj (middle E X)) V) (hx : x ∈ W)
    (i : W ≤ V) :
    liftValue (rst ((HolomorphicOpen.functor E T).obj (middle E X)) i w) x = liftValue w x :=
  liftValue_restrict i w hx

example (g : HolomorphicFunction E V) (hx : x ∈ V) :
    liftValue (V := V) (action ((unitIso E T).inv ≫
      (HolomorphicOpen.functor E T).map (StructureResolution.inclusion E X)) V g) x =
        g ⟨x,hx⟩ := liftValue_inclusion g hx

variable {ι : Type} {L : LineCocycle E T ι} {s : L.sections}
  {q : ∀ y, moduleStalk (quotient E X) y}
  {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  {k : C → T} (hk : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ k)
  {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  {j : D → T} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hs : IsDefiningSection s (range j))
  (he : Topology.IsClosedEmbedding j)
  (hd : ∀ y, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  [T2Space D] {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : T → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (hf : ∀ b, ((p ∘ j) ⁻¹' {b}).Finite)
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (η : (canonicalLine E T).sections)
  (U : Opens B) (t : (L.pullback hj).sectionsOn (fibreTube (hp.comp hj).continuous U))
  (b : U)
  (hc : ∀ x, p (k x) = b.val) (hin : Function.Injective k)
  (hdi : ∀ x, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) k x))
  (hdp : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p (k x)))
  (hsur : ∀ x, p x = b.val → x ∈ range k)
  (ht : ∀ y, (p ∘ j) y = b.val → modelDifferential ℂ ℂ (p ∘ j) y 1 ≠ 0)

open LineCocycle.IsDefiningSection

example {i : C → X} {η : C → ℂ} {z : ℂ} (h : HasResidueSum q i η z) (a : ℂ) :
    HasResidueSum q i (fun x ↦ a * η x) (a * z) := h.smul a

example [CompactSpace C] [T2Space C] {i : C → X} {η : C → ℂ} {z w : ℂ}
    (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) (h : HasResidueSum q i η z) (h' : HasResidueSum q i η w) :
    z = w := h.unique hi h'

include hs he hd in
example (v : (L.pullback hj).sectionsOn (fibreTube hj.continuous V))
    (hV : ∀ z, k z ∈ V)
    (hl : IsLift (principalPartsInclusion s) (L.pullbackUnit hj) (V := V) v q) :
    ∃ a : C → ℂ, RepresentsPrincipalParts (StructureResolution.inclusion E X)
      (StructureResolution.projection E X) q (Subtype.val ∘ k) (L.pullbackSections hk s) a := by
  obtain ⟨a,_,ha⟩ := hl.exists_numerator hk hj hs he hd v hV
  exact ⟨a,ha⟩

include hin hsur ht in
example (h : IsLift (principalPartsInclusion s) (L.pullbackUnit hj)
      (V := fibreTube hp.continuous U) t q) :
    HasResidueSum q (Subtype.val ∘ k) (fibreOneForm e hp hk hc hdi hdp η).val
      ((show (canonicalLine ℂ B).sectionsOn U from
        action (principalPartsTrace hj hs e he hd hp hpr hf η) U t).val b) :=
  h.hasResidueSum_trace hk hj hs he hd hp hpr hf e η U t b hc hin hdi hdp hsur ht

end PrincipalPartTraceSumTests

section EllipticImageDualityTests

open TopologicalSpace CategoryTheory Oka.Stein.Open Oka.Transfer LineCocycle StructureResolution

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {A R : LineCocycle ℂ B B}
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
  (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)
  (a a' : LocalResiduePairing hp hpr e φ ρ) {b : B}

example (U : Opens B) (u : U)
    (h : ∀ x, p x = u.val → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (x : ↥(p ⁻¹' {u.val})) :
    let F := regularFibreAtlas e hp u.val h
    letI := F.chartedSpace
    fibreJacobian e (fibreToTube hp u) (tubeProjection hp.continuous U) x =
      fibreJacobian e (Subtype.val : ↥(p ⁻¹' {u.val}) → X) p x := by
    let F := regularFibreAtlas e hp u.val h
    let := F.chartedSpace
    exact fibreJacobian_fibreToTube hp u F.contMDiff_val e x

include hpr in
example {q : ∀ y, moduleStalk (quotient E X) y}
    {h : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)}
    {z w : ℂ} (hz : HasFibreResidue hp e φ.hom q b h z)
    (hw : HasFibreResidue hp e φ.hom q b h w) : z = w :=
  hz.unique (hpr.isCompact_preimage isCompact_singleton) hw

example (hb : b ∈ up a.U a.W) (hb' : b ∈ up a'.U a'.W) :
    a.u.val ⟨b,hb⟩ = a'.u.val ⟨b,hb'⟩ := a.agree a' hb hb'

example (h : ∀ c : B, ∃ d : LocalResiduePairing hp hpr e φ ρ, c ∈ up d.U d.W) :
    ∃! f : A.Iso (R.homLine (canonicalLine ℂ B)),
      ∀ (d : LocalResiduePairing hp hpr e φ ρ) (v : up d.U d.W),
        f.hom.val v.val = d.u.val v :=
  LocalResiduePairing.existsUnique_iso hp hpr e φ ρ h

variable [T2Space B] [PreconnectedSpace X] [PreconnectedSpace B] [Nontrivial B]
  (c : B) (hd : ∀ x, p x = c → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFibreAtlas e hp c hd).genus = 1)

include hpr hc hg

example : ∃! f : A.Iso (R.homLine (canonicalLine ℂ B)),
    ∀ (d : LocalResiduePairing hp hpr e φ ρ) (v : up d.U d.W),
      f.hom.val v.val = d.u.val v :=
  existsUnique_elliptic_residue_iso hp hpr e c hd hc hg φ ρ

include φ ρ in
example : Nonempty (A.Iso (R.homLine (canonicalLine ℂ B))) :=
  elliptic_residue_iso hp hpr e c hd hc hg φ ρ

include ρ in
example : Nonempty ((R.homLine (canonicalLine ℂ B)).moduleSheaf ≅
    (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf) :=
  elliptic_canonicalImage_of_firstImage hp hpr e c hd hc hg ρ

example : ∃ L : LineCocycle ℂ B B, Nonempty (L.moduleSheaf ≅ holomorphicFirstDirectImage hp) ∧
    Nonempty ((L.homLine (canonicalLine ℂ B)).moduleSheaf ≅
      (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf) :=
  exists_elliptic_image_duality hp hpr e c hd hc hg

end EllipticImageDualityTests

section EllipticDualFormulaTests

open LineCocycle CurveDivisor CategoryTheory
variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  [T2Space B] [PreconnectedSpace X] [ConnectedSpace B] [CompactSpace B] [Nontrivial B]
  (c : B) (hd : ∀ x, p x = c → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFibreAtlas e hp c hd).genus = 1)

include hpr hc hg

example {A R : LineCocycle ℂ B B}
    (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
    (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp) :
    Nontrivial ((A.pullback hp).cohomology 2) ∧
      Nontrivial (((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X)) :=
  elliptic_image_nonvanishing hp hpr e c hd hc hg φ ρ

example {ι : Type*} (L : LineCocycle ℂ B ι) :
    Nonempty ((L.pullback hp).Hom (canonicalLine E X) ≃ₗ[ℂ]
      Module.Dual ℂ ((L.pullback hp).cohomology 2)) :=
  L.elliptic_pullback_duality hp hpr e c hd hc hg

example : Nonempty ((canonicalLine E X).sections ≃ₗ[ℂ] Module.Dual ℂ (holomorphicCohomology E X 2)) :=
  elliptic_structure_duality hp hpr e c hd hc hg

example : plurigenus E X 1 = finrank ℂ (holomorphicCohomology E X 2) :=
  plurigenus_one_eq_finrank_second_of_elliptic hp hpr e c hd hc hg

omit hpr hc hg in
example {A : LineCocycle ℂ B B}
    (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
    (s : A.sections) (x : X) :
    (directSectionsEquiv hp φ s).val x = (evaluationHom hp φ.hom).val x * s.val (p x) :=
  directSectionsEquiv_apply hp φ s x

variable [CompactSpace X] (hm : IsRelativelyMinimal E p)

omit hpr
include hm

example {R : LineCocycle ℂ B B} (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)
    (hs : Function.Surjective p) :
    let A := R.homLine (canonicalLine ℂ B)
    ∃ (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
      (ψ : ((A.pullback hp).tensor (multipleFibreLine hp hs)).Iso (canonicalLine E X)),
      ψ.toHomLine.sectionsEquiv (multipleFibreSection hp hs) = evaluationHom hp φ.hom := by
  obtain ⟨φ,ψ,he,_⟩ := elliptic_formula_of_firstImage hp e c hd hc hg hm ρ hs
  exact ⟨φ,ψ,he⟩

example : ∃ (hs : Function.Surjective p) (R : LineCocycle ℂ B B),
    Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage hp) ∧
    structureEulerChar E X = -R.degree ∧
    let A := R.homLine (canonicalLine ℂ B)
    A.degree = 2 * (curveGenus B : ℤ) - 2 + structureEulerChar E X ∧
    ∀ k : ℕ, Nonempty ((roundedLine A (multipleFibreCorrection hp hs) k).moduleSheaf ≅
      (holomorphicPushforward hp).obj ((canonicalLine E X).power k).moduleSheaf) ∧
      plurigenus E X k = finrank ℂ (roundedLine A (multipleFibreCorrection hp hs) k).sections := by
  obtain ⟨hs,R,hR,hχ,hA,_,_,_,_,h⟩ := exists_elliptic_dual_formula hp e c hd hc hg hm
  exact ⟨hs,R,hR,hχ,hA,h⟩

end EllipticDualFormulaTests

section EllipticGeometricOrderTests

open Function LineCocycle CategoryTheory CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFibreAtlas e hp c hd).genus = 1)
  (hm : IsRelativelyMinimal E p)
  (hs : Surjective p)

example (k : ℕ) :
    commonDenominator (multipleFibreCorrection hp hs) ∣ k ↔
      ∀ b, fibreMultiplicity hp hs b ∣ k :=
  commonDenominator_multipleFibreCorrection_dvd_iff hp hs k

example :
    ellipticDegree hp hs =
      2 * (curveGenus B : ℚ) - 2 + (structureEulerChar E X : ℚ) +
        ∑ b ∈ (finite_multipleFibreValues hp hs).toFinset,
          (1 - (fibreMultiplicity hp hs b : ℚ)⁻¹) :=
  ellipticDegree_eq_sum hp hs

include hc hg hm

example {R : LineCocycle ℂ B B} (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)
    (k : ℕ) (hk : 0 < k) :
    let A := R.homLine (canonicalLine ℂ B)
    ∃ ψ : (roundedLine A (multipleFibreCorrection hp hs) k).moduleSheaf ≅
        (holomorphicPushforward hp).obj ((canonicalLine E X).power k).moduleSheaf,
      (∀ x, (evaluationHom hp ψ.hom).val x ≠ 0) ↔ ∀ b, fibreMultiplicity hp hs b ∣ k := by
  obtain ⟨ψ,_,hψ⟩ := exists_elliptic_power_evaluation hp e c hd hc hg hm hs ρ k
  exact ⟨ψ,hψ hk⟩

example {R : LineCocycle ℂ B B} (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp) :
    canonicalOrder E X = (finite_multipleFibreValues hp hs).toFinset.lcm
      (fibreMultiplicity hp hs) * orderOf
        (clearedLine (R.homLine (canonicalLine ℂ B)) (multipleFibreCorrection hp hs)).picardClass :=
  elliptic_canonicalOrder_lcm hp e c hd hc hg hm hs ρ

example (b : B) : fibreMultiplicity hp hs b ∣ canonicalOrder E X :=
  fibreMultiplicity_dvd_canonicalOrder_of_elliptic hp e c hd hc hg hm hs b

example : kodairaDimension E X = 0 ↔ (canonicalLine E X).IsTorsion :=
  kodairaDimension_eq_zero_iff_elliptic hp e c hd hc hg hm

example : kodairaDimension E X = 1 ↔ 0 < ellipticDegree hp hs :=
  kodairaDimension_eq_one_iff_elliptic hp e c hd hc hg hm hs

example (hz : ellipticDegree hp hs = 0) (k : ℕ) :
    plurigenus E X k = if canonicalOrder E X ∣ k then 1 else 0 :=
  plurigenus_of_ellipticDegree_zero hp e c hd hc hg hm hs hz k

example (hb : curveGenus B = 0) (k : ℕ) :
    plurigenus E X k =
      (roundedDegree (multipleFibreCorrection hp hs) (structureEulerChar E X - 2) k + 1).toNat :=
  plurigenus_of_elliptic_genus_zero hp e c hd hc hg hm hs hb k

open scoped Classical in
example (hb : curveGenus B = 0) (hz : ellipticDegree hp hs = 0) (k : ℕ) :
    plurigenus E X k = if ∀ b, fibreMultiplicity hp hs b ∣ k then 1 else 0 :=
  plurigenus_of_elliptic_genus_zero_of_degree_zero hp e c hd hc hg hm hs hb hz k

end EllipticGeometricOrderTests

section EllipticOrbifoldTests

open Function LineCocycle CategoryTheory CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFibreAtlas e hp c hd).genus = 1)
  (hm : IsRelativelyMinimal E p)
  (hs : Surjective p)

example {b : ℕ} (h : (b : ℤ) = 2 * (curveGenus B : ℤ) + structureEulerChar E X) :
    ellipticDegree hp hs = orbifoldDegree b (multipleFibreList hp hs) :=
  ellipticDegree_eq_orbifoldDegree hp hs h

example (h : 0 ≤ 2 * (curveGenus B : ℤ) + structureEulerChar E X)
    (hz : ellipticDegree hp hs = 0) (a : B) : fibreMultiplicity hp hs a ∣ 12 :=
  (commonDenominator_multipleFibreCorrection_dvd_iff hp hs 12).mp
    (commonDenominator_dvd_twelve_of_ellipticDegree_zero hp hs h hz) a

include hc hg hm

example : kodairaDimension E X ≤ 1 := kodairaDimension_le_one_of_elliptic hp e c hd hc hg hm

example {k : ℕ} (hk : 0 < k) {f : X → ℂ} (hf : f ∈ canonicalPower E X (k : ℤ))
    (hf' : f ≠ 0) {x : X} (hx : f x = 0) : kodairaDimension E X = 1 :=
  kodairaDimension_eq_one_of_elliptic_vanishing hp e c hd hc hg hm hk hf hf' hx

example (hb : curveGenus B = 0) (hχ : 0 ≤ structureEulerChar E X) :
    kodairaDimension E X = 0 ↔ ((canonicalLine E X).power 12).IsTrivial :=
  kodairaDimension_eq_zero_iff_twelfth_power_of_elliptic hp e c hd hc hg hm hb hχ

example (hb : curveGenus B = 0) (hχ : 0 ≤ structureEulerChar E X) :
    kodairaDimension E X = ⊥ ↔ plurigenus E X 12 = 0 :=
  kodairaDimension_eq_bot_iff_plurigenus_twelve_of_elliptic hp e c hd hc hg hm hb hχ

example (hb : curveGenus B = 0) (hχ : 0 ≤ structureEulerChar E X) :
    kodairaDimension E X = 1 ↔
      ∃ f ∈ canonicalPower E X 12, f ≠ 0 ∧ ∃ x, f x = 0 :=
  kodairaDimension_eq_one_iff_twelfth_vanishing_of_elliptic hp e c hd hc hg hm hb hχ

example (hb : curveGenus B = 0) (hχ : structureEulerChar E X = 0)
    (hl : (multipleFibreList hp hs).Perm [2, 4, 4]) : canonicalOrder E X = 4 := by
  have hk : kodairaDimension E X = 0 :=
    (kodairaDimension_eq_zero_iff_multipleFibreList hp e c hd hc hg hm hs hb hχ.ge).mpr
      (.inr (.inr ⟨hχ,.inr (.inr (.inl hl))⟩))
  have hz := ellipticDegree_eq_zero_of_kodairaDimension_zero hp e c hd hc hg hm hs hk
  rw [canonicalOrder_of_elliptic_genus_zero hp e c hd hc hg hm hs hb hz,
    commonDenominator_of_multipleFibreList hp hs hl]
  decide

example (hb : curveGenus B = 0) (hχ : 0 ≤ structureEulerChar E X) (k : ℕ) :
    plurigenus E X k =
      (roundedOrbifoldDegree (structureEulerChar E X).toNat (multipleFibreList hp hs) k + 1).toNat :=
  plurigenus_eq_roundedOrbifoldDegree_of_elliptic hp e c hd hc hg hm hs hb hχ k

example (hb : 2 ≤ curveGenus B) (hχ : 0 ≤ structureEulerChar E X) :
    kodairaDimension E X = 1 :=
  (kodairaDimension_eq_one_iff_elliptic_of_pos_genus hp e c hd hc hg hm hs (by omega) hχ).mpr
    (.inl hb)

example {R : LineCocycle ℂ B B} (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)
    (hb : curveGenus B = 1) (hu : multipleFibreValues hp hs = ∅) :
    canonicalOrder E X = orderOf R.picardClass :=
  canonicalOrder_of_elliptic_base_no_multiples hp e c hd hc hg hm hs ρ hb hu

example {R : LineCocycle ℂ B B} (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)
    (hb : curveGenus B = 1) (hχ : structureEulerChar E X = 0)
    (hu : multipleFibreValues hp hs = ∅) : kodairaDimension E X = 0 ↔ R.IsTorsion := by
  simpa only [hb,hχ,hu,true_and] using
    kodairaDimension_eq_zero_iff_elliptic_of_pos_genus hp e c hd hc hg hm hs ρ (by omega) hχ.ge

end EllipticOrbifoldTests

section PencilIntersectionTests

open LineCocycle

variable {E X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  {A : LineCocycle E X ι} {s t : A.sections} (D : IsCompactDivisor s)
  (d : finrank ℂ E = 2)

include D d in
example (M : LineCocycle E X ι) :
    M.intersectionNumber d A + 1 - arithmeticGenus s +
      finrank ℂ (M.cohomology 1) - finrank ℂ ((A.homLine M).cohomology 1) ≤
    (finrank ℂ M.sections : ℤ) - finrank ℂ (A.homLine M).sections :=
  D.intersectionNumber_le_section_difference d M

include D d in
example {r : ℤ} (hsq : 0 ≤ A.intersectionNumber d A)
    (hb : ∀ {κ : Type} (M : LineCocycle E X κ),
      (finrank ℂ M.sections : ℤ) - finrank ℂ (A.homLine M).sections ≤ r) :
    (canonicalLine E X).intersectionNumber d A = 0 :=
  D.intersectionNumber_eq_zero_of_section_bound d hsq hb _

variable (h : ∀ j : ↥(divisorComponents s), ∀ {κ : Type} (M : LineCocycle E X κ),
      ∀ v : M.sections, (∃ x ∈ j.val, v.val x ≠ 0) →
        ∀ u : M.sections, ∃ c : ℂ, ∀ x ∈ j.val, u.val x = c * v.val x)

include D h in
example (M : LineCocycle E X ι) :
    (finrank ℂ M.sections : ℤ) - finrank ℂ (A.homLine M).sections ≤
      ∑ᶠ j : ↥(divisorComponents s), (D.weight j : ℤ) :=
  D.finrank_sub_le_sum_weight h M

include D d h in
example (ht : ∀ j : ↥(divisorComponents s), ∃ x ∈ j.val, t.val x ≠ 0)
    (x : X) (hx : s.val x = 0) : t.val x ≠ 0 := by
  intro hz
  have hm : x ∈ commonZeros s t := ⟨hx, hz⟩
  rw [D.commonZeros_eq_empty_of_proportional d h ht] at hm
  exact hm.elim

end PencilIntersectionTests

section MeromorphicFieldTests

open Filter Function holomorphicGerms
open scoped Topology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M] (x : M)

example : UniqueFactorizationMonoid (holomorphicGerms E x) := inferInstance

example (F : meromorphicFunctions E M) :
    ∃ f g : M → ℂ, ∀ᶠ y in 𝓝 x, ComplexGeometry.MeromorphicFunction.ReducedAt E F.val f g y :=
  ComplexGeometry.MeromorphicFunction.exists_reduced_representatives F x

-- The denominator of the reciprocal vanishes at the origin.
example : ∃ F : meromorphicFunctions ℂ ℂ,
    ComplexGeometry.MeromorphicFunction.RepresentsAt ℂ F.val 1 id 0 := by
  let u := fun z : ℂ ↦ toFraction ℂ z 1 / toFraction ℂ z (ofFun contMDiffAt_id)
  have h (z : ℂ) : ComplexGeometry.MeromorphicFunction.RepresentsAt ℂ u 1 id z := by
    refine ⟨contMDiffAt_const, contMDiffAt_id, ?_, rfl⟩
    rw [Ne, ofFun_eq_zero_iff]
    intro he
    obtain rfl : z = 0 := he.self_of_nhds
    have ht : ∀ᶠ y in 𝓝[≠] (0 : ℂ), y = 0 := he.filter_mono nhdsWithin_le_nhds
    obtain ⟨y, hy, hne⟩ := (ht.and self_mem_nhdsWithin).exists
    exact hne hy
  exact ⟨⟨u, fun _ ↦ ⟨1, id, Eventually.of_forall h⟩⟩, h 0⟩

example [PreconnectedSpace M] (F G : meromorphicFunctions E M)
    (he : F.val x = G.val x) : F = G :=
  meromorphicFunctions.injective_germ (E := E) x he

variable [ConnectedSpace M]

example : Field (meromorphicFunctions E M) := inferInstance

example (F : meromorphicFunctions E M) : (F⁻¹).val x = (F.val x)⁻¹ :=
  map_inv₀ (meromorphicFunctions.germ E x) F

example : Injective (algebraMap ℂ (meromorphicFunctions E M)) :=
  meromorphicFunctions.injective_constants E M

example (h : algebraicDimension E M = 1) :
    ∃ F : meromorphicFunctions E M, ∀ c : ℂ, F ≠ algebraMap ℂ (meromorphicFunctions E M) c :=
  exists_nonconstant_meromorphicFunction E M (by rw [h]; exact one_ne_zero)

end MeromorphicFieldTests

section PencilBasePointTests

open LineCocycle holomorphicGerms

variable {E X : Type} {ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] {A : LineCocycle E X ι} {s t : A.sections}

example (F : meromorphicFunctions E X) :
    ∃ (L : LineCocycle E X X) (u v : L.sections) (hv : Dense {x | v.val x ≠ 0}),
      meromorphicQuotient u v hv = F ∧
      ∀ x, IsRelPrime (sectionGerm u x) (sectionGerm v x) :=
  exists_reduced_sections F

example (ht : Dense {x | t.val x ≠ 0}) (c : ℂ) :
    meromorphicQuotient s t ht = algebraMap ℂ (meromorphicFunctions E X) c ↔ s = c • t :=
  meromorphicQuotient_eq_constant_iff ht c

example (ht : Dense {x | t.val x ≠ 0}) {x : X} (hsx : s.val x = 0) (htx : t.val x ≠ 0) :
    ∃ g : holomorphicGerms E x, toFraction E x g = (meromorphicQuotient s t ht).val x ∧
      value g = 0 := by
  obtain ⟨g, he, hg⟩ := exists_germ_meromorphicQuotient s t ht htx
  exact ⟨g, he, by rw [hg, hsx, zero_div]⟩

variable [ConnectedSpace X] (ha : algebraicDimension E X ≤ 1)
  {K : LineCocycle E X κ} {v : K.sections}

include ha in
example (hs : s ≠ 0) (ht : t ≠ 0) (hv : v ≠ 0) (u : K.sections) :
    ∃ Z : Set ℂ, Z.Finite ∧
      ∀ x, s.val x = 0 → t.val x ≠ 0 → v.val x ≠ 0 → u.val x / v.val x ∈ Z :=
  finite_ratios_along_zero ha hs ht hv u

include ha in
example {C : Set X} (hC : IsIrreducibleAnalyticSubset E C)
    (hs : s ≠ 0) (hz : ∀ x ∈ C, s.val x = 0)
    (ht : ∃ x ∈ C, t.val x ≠ 0) (hv : ∃ x ∈ C, v.val x ≠ 0) (u : K.sections) :
    ∃ c : ℂ, ∀ x ∈ C, u.val x = c * v.val x :=
  proportional_on_pencil_member ha hs hC hz ht hv u

variable [T2Space X] [CompactSpace X] (d : finrank ℂ E = 2)

include ha d

example (hs : s ≠ 0) (hf : (commonZeros s t).Finite) :
    (canonicalLine E X).intersectionNumber d A = 0 :=
  intersectionNumber_eq_zero_of_pencil d ha hs hf _

example (h : ∀ x, IsRelPrime (sectionGerm s x) (sectionGerm t x)) :
    commonZeros s t = ∅ :=
  commonZeros_eq_empty_of_isRelPrime d ha h

example (F : meromorphicFunctions E X) :
    ∃ (L : LineCocycle E X X) (u v : L.sections) (hv : Dense {x | v.val x ≠ 0}),
      meromorphicQuotient u v hv = F ∧ commonZeros u v = ∅ :=
  exists_sections_without_commonZeros d ha F

end PencilBasePointTests

section AlgebraicPencilTests

open LineCocycle RiemannSphere Function
open scoped RiemannSphere

variable {E X : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] {A : LineCocycle E X ι}
  (s t : A.sections) (h : commonZeros s t = ∅)

example (x : X) : pencilMap s t h x = infinity ↔ t.val x = 0 :=
  pencilMap_eq_infinity_iff s t h

example (x : X) (c : ℂ) : pencilMap s t h x = ↑c ↔ s.val x = c * t.val x :=
  pencilMap_eq_coe_iff s t h c

example : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (pencilMap s t h) := contMDiff_pencilMap s t h

variable [T2Space X] [CompactSpace X] [ConnectedSpace X] (d : finrank ℂ E = 2)
  (ha : algebraicDimension E X = 1)

example (ht : t ≠ 0) (hn : ∀ c : ℂ, s ≠ c • t) : Surjective (pencilMap s t h) :=
  surjective_pencilMap s t h ht hn

include d ha in
example : ∃ f : X → RiemannSphere, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f ∧ Surjective f :=
  exists_sphere_map_of_algebraicDimension_one d ha

variable {B C : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]
  [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [T2Space C] [CompactSpace C] [ConnectedSpace C]
  {p : X → B} {q : X → C} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hq : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q) (hc : ∀ z, IsConnected (p ⁻¹' {z}))

include ha hc

include d in
example (b : B) : arithmeticGenus (fibreDivisorSection hp b) = 1 :=
  arithmeticGenus_fibre_eq_one_of_algebraicDimension_le_one hp b ha.le hc d

example (e : E ≃ₗ[ℂ] ℂ × ℂ) (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    (regularFibreAtlas e hp b hd).genus = 1 :=
  genus_regularFibre_eq_one_of_algebraicDimension_le_one hp b ha.le hc e hd

include d hp hq

example : ∃! g : B → C, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g ∧ g ∘ p = q :=
  existsUnique_curve_factor_of_algebraicDimension_le_one hp ha.le hq d hc

example (ht : ∀ z, IsConnected (q ⁻¹' {z})) :
    ∃! φ : B ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ C, ∀ x, φ (p x) = q x :=
  existsUnique_curve_equiv_of_algebraicDimension_le_one hp ha.le hq d hc ht

end AlgebraicPencilTests

section PuncturedDiscRootTests

open ComplexGeometry.UpperDisc Function

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
  [PathConnectedSpace X] [LocallyPathConnectedSpace X]

example {q : Y → B} {p : C(X,B)} (hq : IsCoveringMap q) (hp : HasLocalProducts p)
    {x : X} {y : Y} (he : q y = p x)
    (hl : (FundamentalGroup.map p x).range =
      (FundamentalGroup.mapOfEq ⟨q,hq.continuous⟩ he).range) :
    ∃ r : C(X,Y), r x = y ∧ q ∘ r = p ∧ IsPathConnected (r ⁻¹' {y}) :=
  hp.exists_lift_with_pathConnected_fibre hq he hl

example : IsCoveringMap (UpperDisc.power (show 0 < 3 by decide)) := covering_power (by decide)

example (y : disc) :
    Nat.card {x : disc // UpperDisc.power (show 0 < 3 by decide) x = y} = 3 :=
  card_fibre_power (by decide) y

example (x : upper) : Infinite {z : upper // proj z = proj x} := infinite_fibre_proj x

example {f : C(X,disc)} (hp : IsProperMap f) (ho : IsOpenMap f)
    {x : X} (hx : f x = proj start) : 0 < (FundamentalGroup.map f x).range.index :=
  index_pos_of_proper_open hp ho hx

example {f : C(X,disc)} (hp : IsProperMap f) (ho : IsOpenMap f)
    (hs : Surjective f) (hl : HasLocalProducts f) :
    ∃ (n : ℕ) (hn : 0 < n) (r : C(X,disc)), UpperDisc.power hn ∘ r = f ∧
      Surjective r ∧ ∃ y, IsPathConnected (r ⁻¹' {y}) :=
  exists_root_of_local_products hp ho hs hl

end PuncturedDiscRootTests

section ConnectedDiscRootTests

open Function TopologicalSpace ComplexGeometry.UpperDisc

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]

example [T2Space B] [LocallyCompactSpace B] {f : X → B} (hf : Continuous f)
    {U : Opens B} (hU : (U : Set B) ⊆ range f) (hp : IsProperMap (Set.rangeFactorization f)) :
    IsProperMap (tubeProjection hf U) :=
  isProperMap_tubeProjection_of_subset_range hf hU hp

example {r : C(X,Y)} {q : C(Y,B)} {a b : Y} (hq : IsCoveringMap q)
    (hp : HasLocalProducts (q.comp r)) (γ : Path a b) (ha : IsPathConnected (r ⁻¹' {a})) :
    IsPathConnected (r ⁻¹' {b}) :=
  isPathConnected_fibre_of_covered_path hq hp γ ha

example [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {f : C(X,disc)} (hp : IsProperMap f) (ho : IsOpenMap f)
    (hs : Surjective f) (hl : HasLocalProducts f) :
    ∃ (n : ℕ) (hn : 0 < n) (r : C(X,disc)), UpperDisc.power hn ∘ r = f ∧
      ∀ y, IsPathConnected (r ⁻¹' {y}) :=
  exists_root_with_pathConnected_fibres hp ho hs hl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] {g : X → ℂ}
  (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ g)

include hg

example (hd : Dense {x | g x ≠ 0}) {f : X → ℂ}
    (hf : ∀ y, g y ≠ 0 → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f y ∧ ‖f y‖ ≤ 1) :
    ∃! F : X → ℂ, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ F ∧ ∀ y, g y ≠ 0 → F y = f y :=
  existsUnique_extension_of_bounded_dense hg hd hf

example {U : Opens X} (hd : Dense (U : Set X)) (hU : ∀ x, x ∈ U ↔ g x ≠ 0)
    {r : U → ℂ} (hr : Continuous r) (hb : ∀ x, ‖r x‖ ≤ 1)
    (he : ∀ x : U, r x ^ 2 = g x.val) :
    ∃! F : X → ℂ, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ F ∧
      (∀ x : U, F x.val = r x) ∧ ∀ x, F x ^ 2 = g x :=
  existsUnique_extension_of_continuous_root hg hd hU (by decide) hr hb he

example [T2Space X] [PreconnectedSpace X] (hr : range g = Metric.ball (0 : ℂ) 1)
    (hp : IsProperMap (Set.rangeFactorization g)) (hz : IsConnected (g ⁻¹' {0}))
    (hd : ∀ x, g x ≠ 0 → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) g x)) :
    ∃ (n : ℕ) (F : X → ℂ), 0 < n ∧ ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ F ∧
      (∀ x, F x ^ n = g x) ∧ range F = Metric.ball (0 : ℂ) 1 ∧
      ∀ w, IsPreconnected (F ⁻¹' {w}) :=
  exists_connected_root hg hr hp hz hd

end ConnectedDiscRootTests

section FibreComponentSpaceTests

open Function TopologicalSpace FibreComponentSpace

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] (p : X → B)

example (x : X) :
    project p ⁻¹' {project p x} = connectedComponentIn (p ⁻¹' {p x}) x :=
  fibre_project p x

example : base p ∘ project p = p := rfl

example (z : FibreComponentSpace p) : IsConnected (project p ⁻¹' {z}) :=
  isConnected_fibre_project p z

example (b : B) : Nat.card ↥(base p ⁻¹' {b}) = Nat.card (ConnectedComponents ↥(p ⁻¹' {b})) :=
  card_fibre_base p b

example (hp : IsProperMap p) (b : B) [LocallyConnectedSpace ↥(p ⁻¹' {b})] :
    (base p ⁻¹' {b}).Finite := finite_fibre_base p b hp

example [T2Space X] (hp : IsProperMap p) (hl : ∀ b, LocallyConnectedSpace ↥(p ⁻¹' {b})) :
    IsProperMap (project p) := isProperMap_project hp hl

example [T2Space X] (hp : IsProperMap p) (hl : ∀ b, LocallyConnectedSpace ↥(p ⁻¹' {b})) :
    T2Space (FibreComponentSpace p) := FibreComponentSpace.t2Space hp hl

example {U : Opens X} (hs : project p ⁻¹' (project p '' (U : Set X)) = (U : Set X))
    {g : U → ℂ} (hg : Continuous g) (hc : ∀ w, IsPreconnected (g ⁻¹' {w}))
    (he : ∀ x y : U, g x = g y → p x.val = p y.val)
    (hf : ∀ x : U, (g '' {y : U | p y.val = p x.val}).Finite) (x y : U) :
    project p x.val = project p y.val ↔ g x = g y :=
  project_eq_iff_of_finite_image hs hg hc he hf x y

end FibreComponentSpaceTests

section SteinFactorizationCurveTests

open Function TopologicalSpace FibreComponentSpace

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (ho : IsOpenMap p)

example (b : B) : LocallyConnectedSpace ↥(p ⁻¹' {b}) :=
  locallyConnectedSpace_fibre hp b

variable [T2Space X]

example (z : FibreComponentSpace p) :
    ∃ a : OpenPartialHomeomorph (FibreComponentSpace p) ℂ,
      z ∈ a.source ∧ IsCurveQuotientChart E (project p) a :=
  exists_quotient_chart hp hpr ho z

example : IsOpenMap (project p) := isOpenMap_project hp hpr ho

example : T2Space (FibreComponentSpace p) :=
  FibreComponentSpace.t2Space hpr (locallyConnectedSpace_fibre hp)

variable [SecondCountableTopology X] (d : E ≃ₗ[ℂ] ℂ × ℂ)

example :
    ∃ _ : ChartedSpace ℂ (FibreComponentSpace p), IsManifold 𝓘(ℂ) ∞ (FibreComponentSpace p) ∧
      ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (project p) ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (base p) :=
  exists_curve_atlas hp hpr ho d

example [ConnectedSpace X] [T2Space B] [Nontrivial B] (hs : Surjective p) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C) (q : X → C) (r : C → B),
      ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ r ∧ r ∘ q = p ∧
      (∀ c, IsConnected (q ⁻¹' {c})) ∧ ∀ b, (r ⁻¹' {b}).Finite := by
  obtain ⟨C,t,c,_,_,_,_,q,r,hq,hr,he,_,_,_,_,hc,hf,_⟩ :=
    exists_stein_factorization_curve hp hpr hs d
  exact ⟨C,t,c,q,r,hq,hr,he,hc,hf⟩

end SteinFactorizationCurveTests

section AlgebraicDimensionOneTests

open Function LineCocycle CategoryTheory

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 1)

include d ha in
example : IsEllipticSurface E X :=
  isEllipticSurface_of_algebraicDimension_one d ha

include d ha in
example :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : X → B) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p), IsProperMap p ∧ Surjective p ∧
      (∀ b, IsConnected (p ⁻¹' {b})) ∧
      ∃ S : Set B, S.Finite ∧ Dense Sᶜ ∧ ∀ b ∉ S, ∃ (e : E ≃ₗ[ℂ] ℂ × ℂ)
        (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)),
        (regularFibreAtlas e hp b hd).genus = 1 := by
  obtain ⟨B,t,c,m,hT,hK,hC,hn,p,h⟩ := exists_ellipticFibration_of_algebraicDimension_one d ha
  obtain ⟨e,_⟩ := h.regular_genus
  obtain ⟨S,hS,hD,hg⟩ := h.off_finite e
  refine ⟨B,t,c,m,hT,hK,hC,hn,p,h.holomorphic,h.proper,h.surjective,h.connected,S,hS,hD,?_⟩
  intro b hb
  obtain ⟨hd,_,he⟩ := hg b hb
  exact ⟨e,hd,he⟩

include ha in
example (hm : IsMinimalSurface E X) :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : X → B) (h : IsEllipticFibration E p) (R : LineCocycle ℂ B B),
        IsRelativelyMinimal E p ∧ Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage h.holomorphic) ∧
        structureEulerChar E X = -R.degree := by
  obtain ⟨B,t,c,m,hT,hK,hC,hn,p,h,hr,_,R,hR,hχ,_⟩ :=
    hm.exists_elliptic_formula_of_algebraicDimension_one ha
  exact ⟨B,t,c,m,hT,hK,hC,hn,p,h,R,hr,hR,hχ⟩

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] {p : X → B}

variable (h : IsEllipticFibration E p) (e : E ≃ₗ[ℂ] ℂ × ℂ) (b : B)

example : Surjective p := h.surjective

example : ∃ (c : B) (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)),
    IsConnected (p ⁻¹' {c}) ∧ (regularFibreAtlas e h.holomorphic c hd).genus = 1 :=
  h.exists_regularFibre_of_equiv e

example (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    (regularFibreAtlas e h.holomorphic b hd).genus = 1 :=
  h.genus_eq_one e b hd

example : arithmeticGenus (fibreDivisorSection h.holomorphic b) = 1 :=
  h.arithmeticGenus_eq_one b

example (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : IsConnected (p ⁻¹' {b})) (hg : (regularFibreAtlas e hp b hd).genus = 1) :
    IsEllipticFibration E p :=
  IsEllipticFibration.of_regularFibre hp hpr e b hd hc hg

include ha h in
example : IsRelativelyMinimal E p ↔ IsMinimalSurface E X :=
  h.isRelativelyMinimal_iff_of_algebraicDimension_le_one ha.le

variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [T2Space C] [CompactSpace C] [ConnectedSpace C] {q : X → C}

include ha h in
example (h' : IsEllipticFibration E q) : ∃! φ : B ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ C, ∀ x, φ (p x) = q x :=
  h.existsUnique_equiv ha.le h'

end AlgebraicDimensionOneTests

section VerticalFieldTests

open Function LineCocycle CategoryTheory

example :
    surfaceVector (LinearEquiv.refl ℂ (ℂ × ℂ)) (LinearMap.fst ℂ ℂ ℂ) = (0,-1) := by
  simp [surfaceVector_apply]

example :
    surfaceVector (LinearEquiv.refl ℂ (ℂ × ℂ)) (LinearMap.snd ℂ ℂ ℂ) = (1,0) := by
  simp [surfaceVector_apply]

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (hU : IsPrimitiveCorrection hp hs U) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {x : X} {i j : κ} (hi : p x ∈ R.domain i)

include hi

example : IsHolomorphicVectorFieldAt (verticalField hp hs R U hU e i) x :=
  holomorphic_verticalField hp hs R U hU e hi

example : modelDifferential E ℂ p x (verticalField hp hs R U hU e i x) = 0 :=
  modelDifferential_verticalField hp hs R U hU e hi

example (hj : p x ∈ R.domain j) :
    R.factor i j (p x) • verticalField hp hs R U hU e j x = verticalField hp hs R U hU e i x := by
  rw [verticalField_change hp hs R U hU e hi hj,smul_smul,
    mul_inv_cancel₀ (R.factor_ne_zero hi hj),one_smul]

example (h : ¬ Surjective (sectionDifferential (primitiveFibreSection hp hs (p x)) x)) :
    verticalField hp hs R U hU e i x = 0 :=
  Classical.byContradiction fun hn ↦ h ((verticalField_ne_zero_iff hp hs R U hU e hi).mp hn)

example (h : Surjective (sectionDifferential (primitiveFibreSection hp hs (p x)) x)) :
    verticalField hp hs R U hU e i x ≠ 0 :=
  (verticalField_ne_zero_iff hp hs R U hU e hi).mpr h

omit hi in
example [T2Space X] [CompactSpace B] [ConnectedSpace B]
    (f : IsEllipticFibration E p) (hm : IsRelativelyMinimal E p) :
    ∃ (L : LineCocycle ℂ B B)
      (u : ((L.homLine (canonicalLine ℂ B)).pullback f.holomorphic).Hom (canonicalLine E X)),
      Nonempty (L.moduleSheaf ≅ holomorphicFirstDirectImage f.holomorphic) ∧
      structureEulerChar E X = -L.degree ∧ IsPrimitiveCorrection f.holomorphic f.surjective u :=
  f.exists_vertical_form hm

end VerticalFieldTests

section VerticalPeriodTests

open Function LineCocycle Filter
open scoped NNReal Topology

example {W : ℂ → ℂ} (h : LipschitzOnWith 1 W Set.univ)
    {γ : ℝ → ℂ} {z : ℂ} (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (z * W (γ t)) t)
    (he : γ 1 = γ 0) (hz : z ≠ 0) (hn : W (γ 0) ≠ 0) :
    1 ≤ ‖z‖ := by
  simpa using one_le_norm_mul_of_return h (z := z) (γ := γ) (mapsTo_univ _ _) hd he hz hn

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (hU : IsPrimitiveCorrection hp hs U) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  [T2Space X] {i : κ} {b : B} (hi : b ∈ R.domain i)

example {v : X → E} {a : X} (hv : IsHolomorphicVectorFieldAt v a) (ha : v a = 0) :
    ∀ᶠ x in 𝓝 a, ∀ γ : ℂ → X, IsHolomorphicTrajectory v γ → γ 0 = x →
      (∀ w : ℂ, ∃ z : ℂ, ‖z‖ ≤ 1 ∧ γ z = γ w) → v x = 0 :=
  hv.eventually_stationary ha zero_le_one

include hi in
example : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ c in 𝓝 b,
    (∀ y, p y = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p y)) →
    ∀ γ : ℂ → X, IsHolomorphicTrajectory (verticalField hp hs R U hU e i) γ →
      p (γ 0) = c → ∀ z : ℂ, z ≠ 0 → γ z = γ 0 → δ ≤ ‖z‖ :=
  exists_vertical_period_bound hp hs R U hU e hi

include hi in
example (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]
    (hb : ∀ᶠ c in 𝓝 b,
      (∀ y, p y = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p y)) →
      ∀ x, p x = c → ∃ γ : ℂ → X,
        IsHolomorphicTrajectory (verticalField hp hs R U hU e i) γ ∧ γ 0 = x ∧
          ∀ v ∈ L, Periodic γ v) :
    IsDefiningSection (primitiveFibreSection hp hs b) (p ⁻¹' {b}) := by
  apply isDefiningSection_primitiveFibre_of_periods hp hs R U hU e hi L (M := 1)
  filter_upwards [hb] with c hc
  intro hd x hx
  obtain ⟨γ,hγ,he,hper⟩ := hc hd x hx
  exact ⟨γ,1,hγ,he,one_ne_zero,by simp,fun v hv ↦ by simpa using hper v hv⟩

example (hm : fibreMultiplicity hp hs b = 1)
    (h : IsDefiningSection (primitiveFibreSection hp hs b) (p ⁻¹' {b})) :
    ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) :=
  (regularValue_iff_primitiveFibre hp hs b).mpr ⟨hm,h⟩

example [CompactSpace B] [ConnectedSpace B] (f : IsEllipticFibration E p)
    (h : IsDefiningSection (primitiveFibreSection f.holomorphic f.surjective b) (p ⁻¹' {b})) :
    ∃ a : EmbeddedAtlas ℂ E (p ⁻¹' {b}), a.genus = 1 :=
  f.exists_genus_one_atlas b h

end VerticalPeriodTests

section TimeCoordinateTests

open Filter Function Metric
open scoped Topology

example (a b : ℂ) :
    HasDerivAt (fun w ↦ discPrimitive a (fun z : ℂ × ℂ ↦ z.1 * z.2) (w,b)) (a * b) a :=
  (eventually_discPrimitive (p := (a,b)) (f := fun z ↦ z.1 * z.2)
    (Eventually.of_forall fun _ ↦ contDiffAt_fst.mul contDiffAt_snd)).self_of_nhds.2

example (z : ℂ × ℂ) (hz : z.2 ≠ 0) :
    ∃ G : ℂ × ℂ → ℂ × ℂ, IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ G z ∧
      (∀ w, (G w).2 = w.2) ∧ ∀ᶠ w in 𝓝 z, fderiv ℂ G w (w.2,0) = (1,0) :=
  exists_product_time_coordinate (f := Prod.snd) (Eventually.of_forall fun _ ↦ contDiffAt_snd) hz

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {V : X → E} {p : X → B} {x : X} {γ η : ℂ → X}

example (h : IsHolomorphicTrajectory V γ) (a : ℂ) :
    IsHolomorphicTrajectory V (fun z ↦ γ (z + a)) :=
  isHolomorphicTrajectory_iff_forall.mpr fun z ↦
    (isHolomorphicTrajectory_iff_forall.mp h (z + a)).translate

example [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ) ∞ B] [FiniteDimensional ℂ E]
    (e : E ≃ₗ[ℂ] ℂ × ℂ) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
    (hd : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) (hn : V x ≠ 0)
    (hv : ∀ y, IsHolomorphicVectorFieldAt V y)
    (ht : ∀ y, modelDifferential E ℂ p y (V y) = 0) :
    HasFibreTimeCoordinate ℂ p V x :=
  exists_fibre_time_coordinate e hp hd (Eventually.of_forall hv) hn (Eventually.of_forall ht)

example (h : HasFibreTimeCoordinate ℂ p V x) (hp : Continuous p) :
    ∃ r : ℝ, 0 < r ∧ ∃ F : ℂ → X → X,
      ∀ t ∈ ball (0 : ℂ) r, p (F t x) = p x ∧ IsTrajectoryAt V (fun z ↦ F z x) t := by
  obtain ⟨r,hr,F,hF⟩ := h.exists_flow_disc hp
  exact ⟨r,hr,F,fun t ht ↦ ⟨(hF.self_of_nhds t ht).projection,(hF.self_of_nhds t ht).trajectory⟩⟩

example [T2Space X] (h : IsHolomorphicTrajectory V γ) (k : IsHolomorphicTrajectory V η)
    (he : γ 0 = η 0) (hv : ∀ t, HasFibreTimeCoordinate ℂ p V (γ t)) : γ = η :=
  funext fun z ↦ eqOn_trajectory_of_time_coordinates isOpen_univ isPreconnected_univ
    (fun t _ ↦ isHolomorphicTrajectory_iff_forall.mp h t)
    (fun t _ ↦ isHolomorphicTrajectory_iff_forall.mp k t)
    (fun t _ ↦ hv t) (mem_univ 0) he (mem_univ z)

example [T2Space X] (hp : IsProperMap p) (b : B)
    (h : ∀ x, HasFibreTimeCoordinate ℂ p V x) :
    ∃ r : ℝ, 0 < r ∧ ∃ F : ℂ → X → X,
      ∀ x, p x = b → ∀ t ∈ ball (0 : ℂ) r, IsFibreFlowAt p V F t x := by
  obtain ⟨W,_,hb,_,r,hr,F,hF⟩ :=
    exists_common_fibre_flow hp isOpen_univ (fun x _ ↦ h x) (mem_univ b)
  exact ⟨r,hr,F,fun x hx ↦ hF x (hx ▸ hb)⟩

end TimeCoordinateTests

section EntireFibreFlowTests

open Function LineCocycle Filter
open scoped Topology

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {p : X → B} {V : X → E}
  {F G : ℂ → X → X} {S : Set B} {b : B}

example (h : IsEntireFibreFlow p V S F) {x : X} (hx : p x ∈ S) (a t : ℂ) :
    F (a - t) (F t x) = F a x := by rw [h.add x hx,sub_add_cancel]

example (h : IsEntireFibreFlow p V S F) (hb : b ∈ S) (x : ↥(p ⁻¹' {b})) (t : ℂ) :
    h.orbit hb (h.orbit hb x t) (-t) = x := by rw [h.orbit_add,neg_add_cancel,h.orbit_zero]

example (h : IsEntireFibreFlow p V S F) (hb : b ∈ S)
    (A : EmbeddedAtlas ℂ E (p ⁻¹' {b})) (hn : ∀ y, p y = b → V y ≠ 0)
    (hc : IsPreconnected (p ⁻¹' {b})) {x : X} (hx : p x = b) {s t : ℂ} :
    s - t ∈ timePeriods p F b ↔ F s x = F t x := by
  rw [h.timePeriods_eq hb A hn hc hx]
  exact h.sub_mem_periods_iff (hx ▸ hb)

example (h : IsEntireFibreFlow p V S F) (hb : b ∈ S)
    (A : EmbeddedAtlas ℂ E (p ⁻¹' {b})) (hn : ∀ y, p y = b → V y ≠ 0)
    (hc : IsPreconnected (p ⁻¹' {b})) {x : X} (hx : p x = b)
    [CompactSpace ↥(p ⁻¹' {b})] :
    Submodule.span ℝ (timePeriods p F b : Set ℂ) = ⊤ := by
  obtain ⟨_,hl⟩ := h.timePeriods_lattice hb A hn hc hx
  exact hl.span_top

example {t : ℂ}
    (ht : t ∈ timePeriods p F b) (x : X) (hx : p x = b) (s : ℂ) :
    F (s + t) x = F s x := (mem_timePeriods.mp ht x hx) s

variable [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (hU : IsPrimitiveCorrection hp hs U) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {i j : κ} (hi : b ∈ verticalFlowDomain hp R e i)

include hi in
example (hc : IsPreconnected (p ⁻¹' {b})) :
    ∃ H, IsEntireFibreFlow p (verticalField hp hs R U hU e i) (verticalFlowDomain hp R e i) H ∧
      ∃ _ : DiscreteTopology (timePeriods p H b), IsZLattice ℝ (timePeriods p H b) := by
  obtain ⟨H,hH⟩ := exists_vertical_flow hp hs R U hU e i
  exact ⟨H,hH,vertical_flow_lattice hp hs R U hU e hH hi hc⟩

variable (hF : IsEntireFibreFlow p (verticalField hp hs R U hU e i) (verticalFlowDomain hp R e i) F)
  (hG : IsEntireFibreFlow p (verticalField hp hs R U hU e j) (verticalFlowDomain hp R e j) G)

include hi hF hG in
example (hj : b ∈ verticalFlowDomain hp R e j) (t : ℂ) (ht : t ∈ timePeriods p F b) :
    R.factor i j b * t ∈ timePeriods p G b :=
  (vertical_timePeriods_change hp hs R U hU e hF hG hi hj t).mpr ht

include hF in
example (hb : b ∈ R.domain i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ c in 𝓝 b, c ∈ verticalFlowDomain hp R e i →
      ∀ t ∈ timePeriods p F c, ‖t‖ < δ → t = 0 := by
  obtain ⟨δ,hδ,h⟩ := exists_timePeriods_bound hp hs R U hU e hF hb
  exact ⟨δ,hδ,h.mono fun _ hc h' t ht hn ↦ Classical.byContradiction fun he ↦ hn.not_ge (hc h' t ht he)⟩

end EntireFibreFlowTests

section LocalPeriodTests

open Function Filter Metric LineCocycle
open scoped Topology

example (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ u v : ℂ, LinearIndependent ℝ ![u,v] ∧ Submodule.span ℤ {u,v} = Λ := by
  obtain ⟨P,hP⟩ := exists_periodPair Λ
  exact ⟨_,_,P.indep,hP⟩

example (P : PeriodPair) :
    periodMap P.ω₁ P.ω₂ (1 / 2,0) ∉ P.lattice := by
  intro h
  have hm := period_eq_zero_of_small_coordinates (P := P)
    (z := (1 / 2,0)) (by norm_num [Prod.norm_def]) h
  have he := injective_periodMap P.indep (hm.trans (map_zero _).symm)
  norm_num at he

example (P : PeriodPair) {L : Submodule ℤ ℂ} (h : P.lattice ≤ L) (hn : L ≠ P.lattice) :
    ∃ z ∈ closedBall (0 : ℝ × ℝ) (1 / 2),
      periodMap P.ω₁ P.ω₂ z ∈ L ∧ periodMap P.ω₁ P.ω₂ z ≠ 0 := by
  by_contra! h'
  exact hn (eq_lattice_of_small_periods P (h P.ω₁_mem_lattice) (h P.ω₂_mem_lattice) h')

example {L : ℂ → Submodule ℤ ℂ} {u v : ℂ → ℂ} (P : PeriodPair)
    (hu : ContinuousAt u 0) (hv : ContinuousAt v 0) (h₁ : u 0 = P.ω₁) (h₂ : v 0 = P.ω₂)
    (hL : L 0 = P.lattice) (ha : ∀ c, u c ∈ L c) (hb : ∀ c, v c ∈ L c)
    (hs : ∀ t : ℂ, (t ∈ L 0 → t = 0) →
      ∀ᶠ z in 𝓝 (t,(0 : ℂ)), z.1 ∈ L z.2 → z.1 = 0) :
    ∀ᶠ c in 𝓝 (0 : ℂ), L c = Submodule.span ℤ {u c,v c} :=
  (eventually_periodPair hu hv (by rw [h₁,h₂]; exact P.indep)
    (by rw [h₁,h₂]; exact hL) (Eventually.of_forall ha) (Eventually.of_forall hb) hs).mono
      fun _ h ↦ h.2

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (hU : IsPrimitiveCorrection hp hs U) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {i : κ} {F : ℂ → X → X}
  (hF : IsEntireFibreFlow p (verticalField hp hs R U hU e i) (verticalFlowDomain hp R e i) F)
  (hc : ∀ c, IsConnected (p ⁻¹' {c})) {b : B} (hb : b ∈ verticalFlowDomain hp R e i)

include hF hc hb

example (t : ℂ) (ht : t ∈ timePeriods p F b) :
    ∃ g : B → ℂ, g b = t ∧ ContinuousAt g b ∧
      ∀ᶠ c in 𝓝 b, g c ∈ timePeriods p F c := by
  obtain ⟨g,hg,hm,_⟩ := vertical_period_graph hp hs R U hU e hF hc hb ht
  exact ⟨g,hg,hm.self_of_nhds.1.continuousAt,hm.mono fun _ h ↦ h.2⟩

example [T2Space X] :
    ∃ u v : B → ℂ, ∀ᶠ c in 𝓝 b,
      ∀ t ∈ timePeriods p F c, ∃ m n : ℤ, m * u c + n * v c = t := by
  obtain ⟨u,v,h⟩ := vertical_periodPair hp hs R U hU e hF hc hb
  refine ⟨u,v,h.mono ?_⟩
  rintro c ⟨_,_,hi,he⟩ t ht
  rw [he] at ht
  exact PeriodPair.mem_lattice (L := ⟨u c,v c,hi⟩) |>.mp ht

end LocalPeriodTests

section PeriodSumsTests

open Function Filter
open scoped Topology

example {L M : Submodule ℤ ℂ} {a : ℂ} (ha : a ≠ 0) (h : ∀ z, a * z ∈ M ↔ z ∈ L) :
    latticeSum M 6 * a ^ 6 = latticeSum L 6 := by
  rw [latticeSum_scale ha h]
  field_simp

example {z w : ℂ} (h : 1 ≤ ‖z - w‖) : squarePeriodIndex 2 z ≠ squarePeriodIndex 2 w := by
  intro he
  linarith [norm_lt_of_squarePeriodIndex_eq (by norm_num) he]

example : ∃ C : ℝ, ∀ L : Submodule ℤ ℂ,
    (∀ t ∈ L, t ≠ 0 → 1 ≤ ‖t‖) → ‖latticeSum L 4‖ ≤ C := by
  obtain ⟨C,-,h⟩ := exists_latticeSum_bound (δ := 1) (by norm_num) (k := 4) (by decide)
  exact ⟨C,h⟩

example {u v : ℂ → ℂ} (h : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ u z ∧
    DifferentiableAt ℂ v z ∧ LinearIndependent ℝ ![u z,v z]) :
    DifferentiableAt ℂ (fun z ↦ latticeSum (Submodule.span ℤ {u z,v z}) 6) 0 :=
  (analyticAt_latticeSum (k := 6) (L := fun z ↦ Submodule.span ℤ {u z,v z}) (by decide)
    (h.mono fun _ hz ↦ ⟨hz.1,hz.2.1,hz.2.2,rfl⟩)).differentiableAt

example (P : PeriodPair) (a : ℂ) :
    periodDiscriminant (a ^ (-4 : ℤ) * latticeSum P.lattice 4)
        (a ^ (-6 : ℤ) * latticeSum P.lattice 6) =
      a ^ (-12 : ℤ) * (P.g₂ ^ 3 - 27 * P.g₃ ^ 2) := by
  rw [periodDiscriminant_scale,periodDiscriminant_eq]

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (hU : IsPrimitiveCorrection hp hs U) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  [T2Space X] {F : κ → ℂ → X → X}
  (hF : ∀ i, IsEntireFibreFlow p (verticalField hp hs R U hU e i)
    (verticalFlowDomain hp R e i) (F i))
  (hc : ∀ c, IsConnected (p ⁻¹' {c}))

include hF hc

example (s t : (R.power (-4)).sections)
    (hs₄ : ∀ i, ∀ b ∈ verticalFlowDomain hp R e i,
      (R.power (-4)).coeff s.val i b = latticeSum (timePeriods p (F i) b) 4)
    (ht₄ : ∀ i, ∀ b ∈ verticalFlowDomain hp R e i,
      (R.power (-4)).coeff t.val i b = latticeSum (timePeriods p (F i) b) 4) :
    s = t :=
  (existsUnique_periodSumSection hp hs R U hU e hF hc (k := 4) (by decide)).unique hs₄ ht₄

example : ∃ d : (R.power (-12)).sections, ∀ i, ∀ b ∈ verticalFlowDomain hp R e i,
    ∀ P : PeriodPair, timePeriods p (F i) b = P.lattice →
      (R.power (-12)).coeff d.val i b = P.g₂ ^ 3 - 27 * P.g₃ ^ 2 := by
  obtain ⟨s,t,h⟩ := exists_vertical_discriminant hp hs R U hU e hF hc
  exact ⟨R.periodDiscriminantSection s t,fun i b hb ↦ (h i b hb).2.2⟩

end PeriodSumsTests

section EllipticEulerBoundTests

open Function Filter
open scoped Topology

example (P : PeriodPair) : ∃ z ∉ P.lattice, P.weierstrassP z = 0 :=
  exists_weierstrassP_eq P 0

example (P : PeriodPair) (h : P.g₂ = 0) : P.g₃ ≠ 0 := by
  intro hz
  exact discriminant_ne_zero_of_periodPair P (by simp [h,hz])

example (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]
    (h : latticeSum L 6 = 0) : latticeSum L 4 ≠ 0 := by
  intro hz
  exact periodDiscriminant_ne_zero L (by simp [periodDiscriminant,h,hz])

example {P Q : PeriodPair} (h : P.weierstrassP =ᶠ[𝓝[≠] 0] Q.weierstrassP) :
    Q.ω₂ ∈ P.lattice := by
  rw [lattice_eq_of_weierstrassP_germ h]
  exact Q.ω₂_mem_lattice

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (hm : IsRelativelyMinimal E p)

include f hm

example : 0 ≤ structureEulerChar E X := f.structureEulerChar_nonneg hm

example (h : 0 < structureEulerChar E X) :
    ∃ x, ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) := by
  by_contra! hd
  exact h.ne' (f.structureEulerChar_eq_zero_of_submersion hm hd)

example [CompactSpace B] : ∃ A : Function.locallyFinsupp B ℤ,
    0 ≤ A ∧ CurveDivisor.degree A = 12 * structureEulerChar E X := by
  obtain ⟨A,hA,-,he⟩ := f.exists_discriminantDivisor hm
  exact ⟨A,hA,he⟩

example [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
    (h : structureEulerChar E X = 0) :
    ∃ D : f.PeriodData, (D.R.power (-12)).IsTrivial := by
  obtain ⟨D⟩ := f.nonempty_periodData hm
  exact ⟨D,D.discriminant,D.euler_eq_zero_iff.mp h⟩

example [CompactSpace B] [ConnectedSpace B] [Nontrivial B] :
    ∃ D : f.PeriodData, ∀ b, D.discriminant.val b = 0 →
      ∃ x, p x = b ∧ ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) := by
  obtain ⟨D⟩ := f.nonempty_periodData hm
  refine ⟨D,fun b hb ↦ ?_⟩
  obtain ⟨x,hx,hp⟩ := D.support_discriminantDivisor_subset
    (show b ∈ Function.support D.discriminantDivisor by rw [D.support_discriminantDivisor]; exact hb)
  exact ⟨x,hp,hx⟩

end EllipticEulerBoundTests

section SmoothFibreEqualityTests

open Filter Function
open scoped Topology

example {P Q : PeriodPair} (h₂ : P.g₂ = Q.g₂) (h₃ : P.g₃ = Q.g₃) :
    P.ω₁ ∈ Q.lattice := by
  rw [← lattice_eq_of_invariants h₂ h₃]
  exact P.ω₁_mem_lattice

example {L M : Submodule ℤ ℂ} [DiscreteTopology L] [IsZLattice ℝ L]
  [DiscreteTopology M] [IsZLattice ℝ M]
    (h₄ : latticeSum L 4 = latticeSum M 4) (h₆ : latticeSum L 6 = latticeSum M 6) : M = L :=
  (lattice_eq_of_latticeSum h₄ h₆).symm

example {L M : Submodule ℤ ℂ} [DiscreteTopology L] [IsZLattice ℝ L]
  [DiscreteTopology M] [IsZLattice ℝ M]
    {a : ℂ} (ha : a ≠ 0)
    (h₄ : a ^ 4 * latticeSum M 4 = latticeSum L 4)
    (h₆ : a ^ 6 * latticeSum M 6 = latticeSum L 6)
    {t : ℂ} (ht : t ∈ L) : a * t ∈ M :=
  (mem_scaled_lattice_of_latticeSum ha h₄ h₆ t).mpr ht

example {v : ℂ → ℂ} (hv : ∀ z, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ v z ∧ v z ≠ 0) :
    ∃ a : ℂ → ℂ, ∀ᶠ z in 𝓝 (0 : ℂ), a z ^ 6 * v z = 1 := by
  obtain ⟨a,ha⟩ := exists_local_period_scale (b := (0 : ℂ)) (u := fun _ ↦ 0)
    (v := v) (x := 0) (y := 1) (Or.inr one_ne_zero)
    (Eventually.of_forall fun z ↦ ⟨contMDiffAt_const,(hv z).1,Or.inr (hv z).2,by simp⟩)
  exact ⟨a,ha.mono fun _ h ↦ h.2.2.2⟩

example {u : ℂ → ℂ} (hu : ∀ z, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ u z ∧ u z ≠ 0) :
    ∃ a : ℂ → ℂ, ∀ᶠ z in 𝓝 (0 : ℂ), a z ^ 4 * u z = 1 := by
  obtain ⟨a,ha⟩ := exists_local_period_scale (b := (0 : ℂ)) (v := fun _ ↦ 0)
    (u := u) (y := 0) (x := 1) (Or.inl one_ne_zero)
    (Eventually.of_forall fun z ↦ ⟨(hu z).1,contMDiffAt_const,Or.inl (hu z).2,by simp⟩)
  exact ⟨a,ha.mono fun _ h ↦ h.2.2.1⟩

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (hm : IsRelativelyMinimal E p) (hχ : structureEulerChar E X = 0)

include f hm hχ

example (b : B) : IsSmoothHypersurface ℂ E (p ⁻¹' {b}) :=
  f.isSmoothHypersurface_of_euler_eq_zero hm hχ b

example (b : B) : ∃ a : EmbeddedAtlas ℂ E (p ⁻¹' {b}), a.genus = 1 :=
  f.exists_genus_one_atlas_of_euler_eq_zero hm hχ b

variable [CompactSpace B] [ConnectedSpace B] [Nontrivial B]

example (b : B) (x : X) (hx : p x = b) :
    Surjective (sectionDifferential (primitiveFibreSection f.holomorphic f.surjective b) x) :=
  (f.isDefiningSection_of_euler_eq_zero hm hχ b).transverse x
    ((primitiveFibreSection_zero_iff _ _ b x).mpr hx)

example (b : B) (hb : fibreMultiplicity f.holomorphic f.surjective b ≠ 1)
    (x : X) (hx : p x = b) : ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) := by
  rw [f.regularPoint_iff_multiplicity_one_of_euler_eq_zero hm hχ x,hx]
  exact hb

example (h : ∀ b, fibreMultiplicity f.holomorphic f.surjective b = 1) :
    ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) :=
  f.submersion_of_euler_eq_zero hm hχ h

end SmoothFibreEqualityTests

section EulerSmoothSupportTests

open Function LineCocycle

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

example {g : M → ℂ} (A : RootPresentation E g) {r s : A.Cover}
    (h : A.parameter r = A.parameter s) (hs : A.parameter s ≠ 0)
    (he : A.projection r = A.projection s) : r = s :=
  A.injOn_projection_fibre hs h rfl he

example [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
    {g : M → ℂ} (A : RootPresentation E g) (ha : A.IsReduced) {r : A.Cover}
    (hr : hypersurfaceRegularLocus E (g ⁻¹' {0}) = g ⁻¹' {0}) (hz : A.parameter r = 0) :
    Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) A.parameter r) :=
  A.surjective_parameter_of_regularLocus ha (hr.symm ▸ (A.parameter_eq_zero_iff r).mp hz)

end EulerSmoothSupportTests

section EllipticEulerTests

open Function LineCocycle

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (hm : IsRelativelyMinimal E p)

include f hm

example (hs : ∀ b, IsSmoothHypersurface ℂ E (p ⁻¹' {b})) :
    structureEulerChar E X = 0 :=
  (f.euler_eq_zero_iff_smooth_supports hm).mpr hs

example (b : B) (hb : ¬ IsSmoothHypersurface ℂ E (p ⁻¹' {b})) :
    0 < structureEulerChar E X :=
  (f.euler_pos_iff_singular_support hm).mpr ⟨b,hb⟩

example (hχ : 0 < structureEulerChar E X) :
    ∃ b, hypersurfaceRegularLocus E (p ⁻¹' {b}) ≠ p ⁻¹' {b} := by
  exact not_forall.mp (mt (f.euler_eq_zero_iff_regularLocus hm).mpr hχ.ne')

example (hs : ∀ b, IsSmoothHypersurface ℂ E (p ⁻¹' {b})) (b : B) :
    ∃ a : EmbeddedAtlas ℂ E (p ⁻¹' {b}), a.genus = 1 :=
  f.exists_genus_one_atlas_of_euler_eq_zero hm ((f.euler_eq_zero_iff_smooth_supports hm).mpr hs) b

variable [CompactSpace B] [ConnectedSpace B] [Nontrivial B]

omit hm in
example (D : f.PeriodData) (b : B) (hb : D.discriminant.val b = 0) :
    hypersurfaceRegularLocus E (p ⁻¹' {b}) ≠ p ⁻¹' {b} :=
  fun h ↦ D.discriminant_ne_zero_of_regularLocus b h hb

example (hs : ∀ b, IsDefiningSection
    (primitiveFibreSection f.holomorphic f.surjective b) (p ⁻¹' {b})) :
    structureEulerChar E X = 0 :=
  (f.euler_eq_zero_iff_primitiveFibre hm).mpr hs

example (hs : ∀ b, IsSmoothHypersurface ℂ E (p ⁻¹' {b})) (x : X) :
    Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) ↔ fibreMultiplicity f.holomorphic f.surjective (p x) = 1 :=
  f.regularPoint_iff_multiplicity_one_of_euler_eq_zero hm
    ((f.euler_eq_zero_iff_smooth_supports hm).mpr hs) x

end EllipticEulerTests

section EllipticProductTests

open Function LineCocycle

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (hm : IsRelativelyMinimal E p)

include f hm

example (h : structureEulerChar E X = 0) (b : B)
    (hb : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
      ∃ Z : Set B, IsOpen Z ∧ b ∈ Z ∧
        ∃ e : PartialDiffeomorph 𝓘(ℂ,E) (𝓘(ℂ).prod 𝓘(ℂ)) X
          (B × AddAction.orbitRel.Quotient L ℂ) ∞,
          e.source = p ⁻¹' Z ∧ e.target = Z ×ˢ univ ∧ ∀ x ∈ e.source, (e x).1 = p x := by
  obtain ⟨L,hd,hl,hc⟩ := f.exists_regular_productCharts hm h
  exact ⟨L,hd,hl,hc b hb⟩

example (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    structureEulerChar E X = 0 :=
  f.euler_eq_zero_of_submersion hm hd

example (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] (q : B ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ C) :
    ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
      IsHolomorphicFibreBundle E ℂ ℂ (AddAction.orbitRel.Quotient L ℂ) (q ∘ p) :=
  f.exists_ellipticBundle_comp_of_submersion hm q.isLocalDiffeomorph q.injective q.surjective hd

example {F : Type} [TopologicalSpace F] [ChartedSpace ℂ F]
    (h : IsHolomorphicFibreBundle E ℂ ℂ F p) :
    ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
      IsHolomorphicFibreBundle E ℂ ℂ (AddAction.orbitRel.Quotient L ℂ) p :=
  (f.submersion_iff_ellipticBundle hm).mp h.surjective_mfderiv

variable [CompactSpace B] [ConnectedSpace B] [Nontrivial B]

example (h : structureEulerChar E X = 0)
    (hn : ∀ b, fibreMultiplicity f.holomorphic f.surjective b = 1) :
    ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
      IsHolomorphicFibreBundle E ℂ ℂ (AddAction.orbitRel.Quotient L ℂ) p :=
  f.exists_ellipticBundle_of_euler_eq_zero hm h hn

example {F : Type} [TopologicalSpace F] [ChartedSpace ℂ F]
    (h : IsHolomorphicFibreBundle E ℂ ℂ F p) :
    ∀ b, fibreMultiplicity f.holomorphic f.surjective b = 1 :=
  ((f.submersion_iff_euler_eq_zero hm).mp h.surjective_mfderiv).2

example (b : B) (hb : fibreMultiplicity f.holomorphic f.surjective b ≠ 1)
    {L : Submodule ℤ ℂ} [DiscreteTopology L] [IsZLattice ℝ L] :
    ¬ IsHolomorphicFibreBundle E ℂ ℂ (AddAction.orbitRel.Quotient L ℂ) p :=
  fun h ↦ hb (((f.ellipticBundle_iff_euler_eq_zero hm).mp
    ⟨L,inferInstance,inferInstance,h⟩).2 b)

end EllipticProductTests

section CurveLatticeTests

open Function

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]

example (hg : curveGenus B = 1) : IsComplexTorus ℂ B :=
  isComplexTorus_iff_curveGenus_eq_one.mpr hg

example (hg : curveGenus B = 1) (b : B) :
    ∃ γ : ℂ → B, γ 0 = b ∧ IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ γ ∧ Surjective γ := by
  obtain ⟨L,hL,hl,e,he⟩ := exists_curve_quotient_of_genus_one hg b
  exact ⟨e ∘ translationProjection L,he,
    fun x ↦ (isLocalDiffeomorph_translationProjection L x).comp _ _ (e.isLocalDiffeomorph _),
    e.surjective.comp Quotient.mk_surjective⟩

example (s : (canonicalLine ℂ B).sections) (hs : ∀ b, s.val b ≠ 0) (b : B) :
    ∃ γ : ℂ → B, γ 0 = b ∧ modelDifferential ℂ ℂ γ 0 1 = (s.val b)⁻¹ := by
  obtain ⟨L,hL,hl,e,he,h⟩ := exists_curve_quotient_of_frame s hs b
  refine ⟨e ∘ translationProjection L,he,?_⟩
  rw [h.velocity,comp_apply,he]

end CurveLatticeTests

section BiellipticDimensionTests

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [ConnectedSpace X]

example (h : IsBiellipticSurface E X) : algebraicDimension E X ≠ 1 :=
  h.one_lt_algebraicDimension.ne'

variable [T2Space X]

example (d : Module.finrank ℂ E = 2) (h : HasEllipticBundle E X)
    (ha : algebraicDimension E X = 1) : canonicalOrder E X = 1 :=
  h.canonicalOrder_of_algebraicDimension_le_one d ha.le

end BiellipticDimensionTests

section PositiveGenusCasesTests

open Function

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (hm : IsRelativelyMinimal E p) (hg : 0 < curveGenus B)
  (ha : algebraicDimension E X ≤ 1)

include f hm hg

example (hk : kodairaDimension E X = 0) (x : X) :
    Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) :=
  ((f.kodaira_eq_zero_iff_genus_one_submersion hm hg).mp hk).2 x

example (hk : kodairaDimension E X ≠ 1) : HasEllipticBundle E X :=
  f.hasEllipticBundle_of_ne_one hm hg hk

include ha

example (hk : kodairaDimension E X ≠ 1) :
    IsPrimaryKodairaSurface E X ∨ IsComplexTorus E X :=
  f.primary_or_torus_of_pos_genus hm hg ha hk

example (hk : kodairaDimension E X ≠ 1) :
    firstBettiNumber X = 3 ∨ firstBettiNumber X = 4 := by
  rcases (f.classification_of_pos_genus hm hg ha).resolve_left hk with
    ⟨_,_,_,_,⟨_,h⟩|⟨_,h⟩⟩
  · exact Or.inl h
  · exact Or.inr h

end PositiveGenusCasesTests

section EllipticGenusZeroNumberTests

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)

include f

example (hk : kodairaDimension E X = 1) : IsProperlyEllipticSurface E X :=
  f.properlyElliptic_iff.mpr hk

variable (hb : curveGenus B = 0)

include hb

example (hχ : structureEulerChar E X = 0) :
    finrank ℂ (holomorphicCohomology E X 1) = 1 := by
  rw [(f.finrank_cohomology_of_genus_zero hb).1,hχ]
  decide

example (hχ : structureEulerChar E X = 1) :
    Subsingleton (holomorphicCohomology E X 1) ∧
      Subsingleton (holomorphicCohomology E X 2) :=
  ⟨(f.subsingleton_first_iff_of_genus_zero hb).mpr hχ.ge,
    (f.subsingleton_second_iff_of_genus_zero hb).mpr hχ.le⟩

example (hχ : structureEulerChar E X = 2) : plurigenus E X 1 = 1 := by
  rw [f.plurigenus_one_of_genus_zero hb,hχ]
  decide

variable (hm : IsRelativelyMinimal E p)

include hm

example (hχ : 2 ≤ structureEulerChar E X) (hk : kodairaDimension E X ≠ 1) :
    (canonicalLine E X).IsTrivial ∧ finrank ℂ (holomorphicCohomology E X 1) = 0 :=
  ((isK3Surface_iff E X).mp (f.k3_of_two_le_of_ne_one hm hb hχ hk).1).2

example [Nontrivial B] (h : IsK3Surface E X) :
    multipleFibreList f.holomorphic f.surjective = [] :=
  ((f.k3_iff_of_genus_zero hm hb).mp h).2

example (hχ : structureEulerChar E X = 0) (hk : kodairaDimension E X = 0) :
    canonicalOrder E X ∣ 12 := by
  rcases f.canonicalOrder_of_euler_zero_of_kodaira_zero hm hb hχ hk with h|h|h|h <;>
    rw [h] <;> decide

end EllipticGenusZeroNumberTests

section HolomorphicChernLiftingTests

open ANNS.AlgebraicTopology Function

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [ParacompactSpace M]

example (a : SingularCohomology M ℤ 2) (ha : singularToHolomorphic E M (Int.castAddHom ℂ) 2 a = 0) :
    ∃ L : LineCocycle E M M, L.firstChern = a :=
  LineCocycle.exists_firstChern_of_singularToHolomorphic_eq_zero E M a ha

example (h : Subsingleton (holomorphicCohomology E M 2)) (a : Singular.IntegralCohomology M 2) :
    ∃ L : LineCocycle E M M, L.firstChernLift = a :=
  LineCocycle.surjective_firstChernLift E M h a

example (h₁ : Subsingleton (holomorphicCohomology E M 1))
    (h₂ : Subsingleton (holomorphicCohomology E M 2))
    (a : Multiplicative (SingularCohomology M ℤ 2)) :
    ∃! b : PicardGroup E M, PicardGroup.firstChern E M b = a := by
  obtain ⟨hi,hs⟩ := PicardGroup.bijective_firstChern E M h₁ h₂
  obtain ⟨b,hb⟩ := hs a
  exact ⟨b,hb,fun c hc ↦ hi (hc.trans hb.symm)⟩

end HolomorphicChernLiftingTests

section NumericalChernTests

open ANNS.AlgebraicTopology Singular

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  (d : finrank ℂ E = 2)
  [ConnectedSpace X] (L : LineCocycle E X X)

example (h₂ : Subsingleton (holomorphicCohomology E X 2)) :
    (∀ K : LineCocycle E X X, L.intersectionNumber d K = 0) ↔
      ∃ n : ℕ, 0 < n ∧ n • L.firstChern = 0 := by
  refine ⟨L.exists_nsmul_firstChern_eq_zero_of_intersection_zero d h₂,?_⟩
  rintro ⟨n,hn,h⟩ K
  exact L.intersection_zero_of_nsmul_firstChern_eq_zero d hn h K

example (K : LineCocycle E X X) :
    L.intersectionNumber d K =
      surfacePairing X d (surfaceIntegralDuality X d L.firstChern)
        (surfaceIntegralDuality X d K.firstChern) :=
  L.intersectionNumber_eq_surfacePairing d K

end NumericalChernTests

section AlgebraicEulerCasesTests

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (hb : curveGenus B = 0)
  (ha : algebraicDimension E X ≤ 1)

include f hb ha

example (h : structureEulerChar E X = 0) (b : B) :
    ∃ n : ℕ, 0 < n ∧ n • ((CurveDivisor.line (CurveDivisor.point b)).pullback
      f.holomorphic).firstChern = 0 :=
  f.exists_fibre_exponent_of_genus_zero hb ha h b

example (h : 0 < structureEulerChar E X) : 2 ≤ structureEulerChar E X := by
  have := f.euler_ne_one_of_genus_zero hb ha
  omega

example (hm : IsRelativelyMinimal E p) (hk : kodairaDimension E X ≠ 1)
    (h : structureEulerChar E X ≠ 0) : IsK3Surface E X :=
  ((f.genus_zero_euler_cases hb ha hm).resolve_left (fun h' ↦ hk h'.2)).resolve_right h

end AlgebraicEulerCasesTests

section EllipticSphereBettiTests

open Function

open Module LineCocycle CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (hb : curveGenus B = 0)
  (ha : algebraicDimension E X ≤ 1)
  (hχ : structureEulerChar E X = 0)

include f hb ha hχ

example [Nontrivial B] (b : B) :
    ∃ n : ℕ, 0 < n ∧ n • (primitiveFibreLine f.holomorphic f.surjective b).firstChern = 0 :=
  f.exists_primitiveFibre_exponent_of_genus_zero hb ha hχ b

example (hm : IsRelativelyMinimal E p) (S : Set B) (hs : S.Finite) :
    firstBettiNumber ↥(p ⁻¹' Sᶜ) = firstBettiNumber X + (Nat.card S : ℕ∞) :=
  f.firstBettiNumber_delete_fibres hb ha hχ hm hs

example (hm : IsRelativelyMinimal E p) : firstBettiNumber X = 1 :=
  f.firstBettiNumber_of_genus_zero_euler_zero hb ha hχ hm

omit hχ in
example (hm : IsRelativelyMinimal E p) (hk : ¬ IsK3Surface E X)
    (hv : ¬ IsClassVII E X) (he : kodairaDimension E X ≠ 1) :
    firstBettiNumber X = 1 ∧ canonicalOrder E X ≠ 1 := by
  rcases f.alternatives_of_genus_zero hb ha hm with h|h|h|⟨h,_,_,hc⟩
  · exact (he h.2).elim
  · exact (hk h).elim
  · exact (hv h).elim
  exact ⟨h,by omega⟩

end EllipticSphereBettiTests

section EllipticSphereInvariantTests

open Function TopologicalSpace

open DirectImage
open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (f : IsEllipticFibration E p)
  (ha : algebraicDimension E X ≤ 1) (hχ : structureEulerChar E X = 0)

include f ha hχ

example {U : Opens RiemannSphere}
    (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) (a : U) :
    Module.finrank ℚ (invariantFibreClasses
      (⟨p,f.holomorphic.continuous⟩ : C(X,RiemannSphere)) a 1) = 2 :=
  f.finrank_invariantFibreClasses_of_euler_zero ha hχ hd a

example {S : Set RiemannSphere} (hs : S.Finite) (hn : S.Nonempty)
    (hd : ∀ x, p x ∉ S → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hx : firstBettiNumber ↥(p ⁻¹' Sᶜ) ≠ ⊤) :
    firstBettiNumber ↥(p ⁻¹' Sᶜ) = ((Nat.card S - 1 + 2 : ℕ) : ℕ∞) :=
  f.firstBettiNumber_punctured_sphere_tube ha hχ hs hn hd hx

end EllipticSphereInvariantTests

section TorsionSurfaceMapTests

open Function
open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [ConnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (d : finrank ℂ E = 2) (ho : 0 < canonicalOrder E X)

include hp d

include ho in
example (hc : ∀ b, IsConnected (p ⁻¹' {b})) : IsEllipticFibration E p :=
  isEllipticFibration_of_canonicalOrder_pos hp d ho hc

include ho in
example (hs : Surjective p) : IsEllipticSurface E X :=
  isEllipticSurface_of_canonicalOrder_pos hp d ho hs

example (hs : Surjective p) :
    IsSecondaryKodairaSurface E X ↔ firstBettiNumber X = 1 ∧ 0 < canonicalOrder E X :=
  isSecondaryKodairaSurface_iff_of_curve_map hp d hs

end TorsionSurfaceMapTests

section EllipticOrderRecognitionTests

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)

include f

example (ho : canonicalOrder E X = 1) (hb : curveGenus B = 0) : IsK3Surface E X :=
  ((f.cases_of_canonicalOrder_one ho).resolve_right (fun h ↦ by have := h.1; omega)).2

example (hm : IsRelativelyMinimal E p) :
    IsSecondaryKodairaSurface E X ↔ firstBettiNumber X = 1 ∧ kodairaDimension E X = 0 :=
  f.secondary_iff hm

end EllipticOrderRecognitionTests

section AlgebraicSurfaceRecognitionTests

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]
  (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 1)

include hm ha

example : IsProperlyEllipticSurface E X ∨ IsClassVII E X ∨ IsK3Surface E X ∨
    IsSecondaryKodairaSurface E X ∨ IsPrimaryKodairaSurface E X ∨ IsComplexTorus E X := by
  rcases hm.classification_of_algebraicDimension_one ha with h|h|⟨_,h|h|h|h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h.1))
  · exact .inr (.inr (.inr (.inl h.1)))
  · exact .inr (.inr (.inr (.inr (.inl h.1))))
  · exact .inr (.inr (.inr (.inr (.inr h.1))))

example (hk : kodairaDimension E X = 0) (hb : firstBettiNumber X = 0) : IsK3Surface E X :=
  (hm.recognition_of_algebraicDimension_one ha).2.2.1.mpr ⟨hk,hb⟩

example (hk : kodairaDimension E X = 0) (hb : firstBettiNumber X = 1) :
    canonicalOrder E X = 2 ∨ canonicalOrder E X = 3 ∨
      canonicalOrder E X = 4 ∨ canonicalOrder E X = 6 :=
  ((hm.recognition_of_algebraicDimension_one ha).2.2.2.1.mpr ⟨hk,hb⟩).canonicalOrder_cases

example (hk : kodairaDimension E X = 0) (hb : firstBettiNumber X = 3) :
    IsPrimaryKodairaSurface E X :=
  (hm.recognition_of_algebraicDimension_one ha).2.2.2.2.1.mpr ⟨hk,hb⟩

example (hk : kodairaDimension E X = 0) (hb : firstBettiNumber X = 4) :
    IsComplexTorus E X :=
  (hm.recognition_of_algebraicDimension_one ha).2.2.2.2.2.mpr ⟨hk,hb⟩

end AlgebraicSurfaceRecognitionTests

section MeromorphicPullbackTests

open Filter Function LineCocycle MeromorphicFunction
open scoped Topology

variable {E F : Type*} {X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  [ConnectedSpace X] (hs : Surjective p)

example [ConnectedSpace Y] : Injective (meromorphicFunctions.pullback hp hs) :=
  meromorphicFunctions.pullback_injective hp hs

example (c : ℂ) : meromorphicFunctions.pullback hp hs
    (algebraMap ℂ (meromorphicFunctions F Y) c) = algebraMap ℂ (meromorphicFunctions E X) c :=
  (meromorphicFunctions.pullback hp hs).commutes c

example {f : meromorphicFunctions F Y} {a b : Y → ℂ} {x : X}
    (h : RepresentsAt F f.val a b (p x)) (hb : ¬ b ∘ p =ᶠ[𝓝 x] 0) :
    RepresentsAt E (meromorphicFunctions.pullback hp hs f).val (a ∘ p) (b ∘ p) x :=
  h.pullback hp hs hb

example {ι : Type} {L : LineCocycle F Y ι} (s t : L.sections)
    (ht : Dense {y | t.val y ≠ 0}) :
    meromorphicFunctions.pullback hp hs (meromorphicQuotient s t ht) =
      meromorphicQuotient (L.pullbackSections hp s) (L.pullbackSections hp t)
        (dense_nonzero_pullbackSections hp t ht hs) :=
  meromorphicFunctions.pullback_meromorphicQuotient hp hs s t ht

example [ConnectedSpace Y] {q : Y → Y} (hq : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,F) ∞ q)
    (ht : Surjective q) (f : meromorphicFunctions F Y) :
    meromorphicFunctions.pullback (hq.comp hp) (ht.comp hs) f =
      meromorphicFunctions.pullback hp hs (meromorphicFunctions.pullback hq ht f) :=
  meromorphicFunctions.pullback_comp hp hs hq ht f

include hp hs in
example [ConnectedSpace Y] (h : algebraicDimension E X ≤ 1) :
    algebraicDimension F Y ≤ 1 :=
  (algebraicDimension_le_of_surjective hp hs).trans h

example {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] [CompactSpace B] {r : X → B}
    (hr : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ r) (ht : Surjective r) (h : algebraicDimension E X ≤ 1) :
    algebraicDimension E X = 1 :=
  h.antisymm (one_le_algebraicDimension_of_curve_map hr ht)

end MeromorphicPullbackTests

section EllipticDescentTests

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (ha : algebraicDimension E X ≤ 1)
  {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  {π : X → Y}

include f ha

example (hπ : IsPointBlowdown E π) :
    ∃! q : Y → B, IsEllipticFibration E q ∧ q ∘ π = p :=
  f.existsUnique_descend_of_pointBlowdown ha hπ

example {n : ℕ} (hπ : IsBlowdownSequence E n π) :
    ∃! q : Y → B, IsEllipticFibration E q ∧ q ∘ π = p :=
  f.existsUnique_descend_of_blowdownSequence ha hπ

example (M : MinimalModel E X) :
    ∃ q : M.Space → B, ∃ g : IsEllipticFibration E q, IsRelativelyMinimal E q ∧
      (∀ b, M.projection ⁻¹' (q ⁻¹' {b}) = p ⁻¹' {b}) ∧
      ∀ u : meromorphicFunctions ℂ B, meromorphicFunctions.pullback f.holomorphic f.surjective u =
        meromorphicFunctions.pullback M.holomorphic M.surjective
          (meromorphicFunctions.pullback g.holomorphic g.surjective u) := by
  obtain ⟨q,⟨g,hm,he⟩,_⟩ := M.existsUnique_elliptic_descend (f.algebraicDimension_eq_one ha) f
  exact ⟨q,g,hm,fun b ↦ (M.compare_fibre he b).1,M.compare_elliptic_pullback f g he⟩

omit ha in
example (hm : IsRelativelyMinimal E p) : canonicalSquare X f.dimension = 0 :=
  f.canonicalSquare_eq_zero hm

end EllipticDescentTests

section AlgebraicModelTests

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]
  (M : MinimalModel E X) (ha : algebraicDimension E X = 1)

include ha

example : algebraicDimension E M.Space = 1 :=
  M.algebraicDimension_eq_one ha

example (hm : IsMinimalSurface E X) :
    canonicalSquare X hm.dimension = 0 ∧ 0 ≤ structureEulerChar E X :=
  hm.numerical_bounds_of_algebraicDimension_one ha

example : canonicalSquare X M.finrank = -(M.steps : ℤ) :=
  M.canonicalSquare_of_algebraicDimension_one ha

example (h : kodairaDimension E X = ⊥) : IsClassVII E M.Space :=
  (M.recognition_of_algebraicDimension_one ha).2.1.mpr h

example (h : kodairaDimension E X = 0) (hb : firstBettiNumber X = 1) :
    IsSecondaryKodairaSurface E M.Space :=
  (M.recognition_of_algebraicDimension_one ha).2.2.2.1.mpr ⟨h,hb⟩

example (d : finrank ℂ E = 2) :
    ∃ N : MinimalModel E X, algebraicDimension E N.Space = 1 ∧
      (IsProperlyEllipticSurface E N.Space ∨ IsClassVII E N.Space ∨
        IsK3Surface E N.Space ∨ IsSecondaryKodairaSurface E N.Space ∨
        IsPrimaryKodairaSurface E N.Space ∨ IsComplexTorus E N.Space) := by
  obtain ⟨⟨N⟩,_,_,_,_,_,_,_,_,_,_,h⟩ := classification_of_algebraicDimension_one d ha
  exact ⟨N,(h N).1,(h N).2.2⟩

end AlgebraicModelTests

section AlgebraicDimensionZeroTests

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X]
  (ha : algebraicDimension E X = 0) {ι : Type*} (A : LineCocycle E X ι)

include ha

example (t : A.sections) (ht : t ≠ 0) (s : A.sections) : ∃ c : ℂ, c • t = s :=
  LineCocycle.exists_smul_of_algebraicDimension_zero ha ht s

example (m : ℤ) : finrank ℂ (canonicalPower E X m) ≤ 1 :=
  finrank_canonicalPower_le_one_of_algebraicDimension_zero ha m

example [CompactSpace X] [T2Space X] : kodairaDimension E X ≤ 0 :=
  kodairaDimension_le_zero_of_algebraicDimension_zero ha

example [CompactSpace X] {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [ConnectedSpace B] {p : X → B}
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (x y : X) : p x = p y :=
  curveMap_eq_of_algebraicDimension_zero ha hp x y

example [T2Space X] (M : MinimalModel E X) : algebraicDimension E M.Space = 0 :=
  M.algebraicDimension_eq_zero ha

end AlgebraicDimensionZeroTests

section EffectiveSquareZeroTests

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]

example (ha : algebraicDimension E X = 0) (d : finrank ℂ E = 2)
    {ι : Type*} {A : LineCocycle E X ι} {s : A.sections} (hs : s ≠ 0)
    (hsq : A.intersectionNumber d A = 0) : (canonicalLine E X).intersectionNumber d A = 0 :=
  LineCocycle.intersectionNumber_eq_zero_of_algebraicDimension_zero d ha hs hsq.ge _

end EffectiveSquareZeroTests

section HolomorphicOneFormTests

open ComplexGeometry.holomorphicOneForms

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {a b x : X} (α β : holomorphicOneForms E X)

example (ha : x ∈ (chartAt E a).source) (hb : x ∈ (chartAt E b).source) (v : E) :
    chartCovector α.val a x v =
      chartCovector α.val b x (tangentCoordChange 𝓘(ℂ,E) a b x v) := by
  rw [chartCovector_change α.val ha hb]
  rfl

example (ha : x ∈ (chartAt E a).source) (v : E) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ chartCovector α.val a y v) x :=
  contMDiffAt_apply α ha v

example {f : X → ℂ} (h : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f) :
    (mvfderiv 𝓘(ℂ,E) f : X → E →L[ℂ] ℂ) ∈ holomorphicOneForms E X :=
  of_primitive h

variable (e : Basis (Fin 2) ℂ E)

example : planeWedge e (e.coord 1) (e.coord 0) = -1 := by
  rw [planeWedge_swap,planeWedge_coord]

example : let T := e.constr ℂ ![(2 : ℂ) • e 1,(3 : ℂ) • e 0]
    planeWedge e ((e.coord 0).comp T) ((e.coord 1).comp T) = -6 ∧
      LinearMap.det T = -6 := by
  intro T
  have h : planeWedge e ((e.coord 0).comp T) ((e.coord 1).comp T) = -6 := by
    norm_num [planeWedge,T,Basis.coord_apply]
  exact ⟨h,by simpa only [planeWedge_comp, planeWedge_coord, mul_one] using h⟩

variable [FiniteDimensional ℂ E] [ConnectedSpace X]

example : wedge e β α = -wedge e α β := wedge_swap e α β

example (ha : algebraicDimension E X = 0) (hα : α ≠ 0) (h : wedge e α β = 0) :
    ∃ c : ℂ, c • α = β :=
  (wedge_eq_zero_iff_smul ha e hα).mp h

end HolomorphicOneFormTests

section AlgebraicDimensionZeroForms

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X]
  (ha : algebraicDimension E X = 0) (d : finrank ℂ E = 2)

include ha d

example : Module.rank ℂ (holomorphicOneForms E X) ≤ 2 :=
  rank_holomorphicOneForms_le_two ha d

example : FiniteDimensional ℂ (holomorphicOneForms E X) :=
  finiteDimensional_holomorphicOneForms_of_algebraicDimension_zero ha d

end AlgebraicDimensionZeroForms

section AlgebraicDimensionZeroParts

open LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  (ha : algebraicDimension E X = 0) (hm : IsMinimalSurface E X)
  (hk : kodairaDimension E X ≠ ⊥)
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections} (hs : s ≠ 0)
  (A : LineCocycle E X κ)

include ha

include hs in
example : 0 ≤ (canonicalLine E X).intersectionNumber hm.dimension L :=
  hm.canonical_nonneg_of_algebraicDimension_zero ha hs

include hk in
example : A.intersectionNumber hm.dimension (canonicalLine E X) = 0 :=
  hm.canonical_intersection_eq_zero ha hk A

include hk in
example (M : MinimalModel E X) : canonicalSquare X M.finrank = -(M.steps : ℤ) :=
  M.canonicalSquare_of_algebraicDimension_zero ha hk

include hm in
example {s : ((canonicalLine E X).power 3).sections} (h : s ≠ 0) :
    arithmeticGenus s = 1 := hm.arithmeticGenus_canonicalPower ha (by decide) h

example (d : finrank ℂ E = 2) (D : IsCompactDivisor s) (hz : ∃ x, s.val x = 0)
    (h : L.intersectionNumber d L = 0) :
    ∃ (μ : Type) (J : LineCocycle E X μ) (t : J.sections),
      DividesSection t s ∧ IsConnected {x | t.val x = 0} ∧ J.intersectionNumber d J = 0 := by
  obtain ⟨μ,J,t,B,hf,hc,hJ⟩ := D.exists_numericallyConnected_part d ha hz h.ge
  exact ⟨μ,J,t,hf,hc.isConnected B d,hJ⟩

include hs in
example (d : finrank ℂ E = 2) (h : 0 ≤ L.intersectionNumber d L) :
    (A.tensor L).holomorphicEulerChar = (L.homLine A).holomorphicEulerChar := by
  rw [holomorphicEulerChar_tensor_of_nonneg d ha hs h,holomorphicEulerChar_homLine_of_nonneg d ha hs h]

include hm in
example {n : ℤ} (hn : 0 < n) {u : ((canonicalLine E X).power n).sections}
    (hu : u ≠ 0) (hz : ∃ x, u.val x = 0) :
    ∃ (μ : Type) (J : LineCocycle E X μ) (t : J.sections), DividesSection t u ∧
      finrank ℂ (moduleCohomology (divisorStructureModule t) 1) = 1 := by
  obtain ⟨μ,J,t,_,hf,_,_,_,_,_,h₁⟩ := hm.exists_genus_one_part ha hn hu hz
  exact ⟨μ,J,t,hf,h₁⟩

end AlgebraicDimensionZeroParts

section AlgebraicDimensionZeroDivisibility

open LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X]
  {ι κ ν : Type*} {L : LineCocycle E X ι} {A : LineCocycle E X κ}
  {B : LineCocycle E X ν} {s : L.sections} {t : A.sections} {v : B.sections}
  (ha : algebraicDimension E X = 0) (ht : t ≠ 0)
  {m : ℕ} (hm : 0 < m) {u : (L.power m).sections} (hu : u ≠ 0)

example (hs : s ≠ 0) (h : ∀ x, sectionGerm s x ∣ sectionGerm t x) :
    DividesSection s t :=
  (dividesSection_iff_dvd_sectionGerm (dense_nonzero hs)).mpr h

example (hs : s ≠ 0) (h : DividesSection (L.powSection s 4) (A.powSection t 4)) :
    DividesSection s t :=
  (dividesSection_pow_iff_of_dense (dense_nonzero hs) (by decide : 0 < 4)).mp h

include ha ht

example (e : A.picardClass = B.picardClass) : DividesSection t v :=
  dividesSection_of_picardClass_eq ha ht v e

include hm hu

example (he : A.picardClass * L.picardClass = B.picardClass) : DividesSection t v :=
  dividesSection_of_effective_power ha ht v he hm hu

example (hv : v ≠ 0) (he : A.picardClass * L.picardClass = B.picardClass) :
    ∃ a : L.sections, a ≠ 0 :=
  exists_section_of_effective_power_difference ha ht hv he hm hu

example (h : Subsingleton L.sections) :
    Subsingleton ((L.tensor A).power ((m : ℤ) + 1)).sections :=
  subsingleton_adjoint_successor ha hm hu ht h

end AlgebraicDimensionZeroDivisibility

section FullDivisorPowers

open LineCocycle CategoryTheory TopologicalSpace

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {x : X} {U : Opens X}
  {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ} {s : L.sections}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

example (hx : x ∈ U) (a : K.sectionsOn U) :
    (K.power 3).stalkEquiv x
      (moduleGerm (K.power 3).moduleSheaf hx ((K.restrict U).powSection a 3)) =
    (K.stalkEquiv x (moduleGerm K.moduleSheaf hx a)) ^ 3 :=
  stalkEquiv_powSectionOn hx a 3

example {a b : holomorphicGerms E x}
    (h : divisorGerm (L.powSection s 2) K x a = divisorGerm (L.powSection s 2) K x b) :
    divisorGerm (L.powSection s 2) (K.power 3) x (a ^ 3) =
      divisorGerm (L.powSection s 2) (K.power 3) x (b ^ 3) :=
  divisorGerm_pow_eq_of_eq h 3

example (u : moduleCohomology (divisorModule s K) 0) :
    ∃ v : moduleCohomology (divisorModule s (K.power 0)) 0,
      ∀ x, divisorGerm s (K.power 0) x 1 = cohomologyZeroGerm _ x v := by
  obtain ⟨v,hv,_⟩ := existsUnique_divisorSection_power u 0
  refine ⟨v,fun x ↦ ?_⟩
  obtain ⟨a,ha⟩ := surjective_divisorGerm s K x (cohomologyZeroGerm _ x u)
  have hz := hv x a ha
  rw [pow_zero] at hz
  exact hz

example (h : Nonempty (divisorStructureModule (L.powSection s 2) ≅
    divisorModule (L.powSection s 2) K)) (n : ℕ) :
    Nonempty (divisorStructureModule (L.powSection s 2) ≅
      divisorModule (L.powSection s 2) (K.power n)) :=
  trivial_divisorModule_power h n

end FullDivisorPowers

section FullDivisorCohomology

open LineCocycle CategoryTheory

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {A : LineCocycle E X ν} {s : L.sections}
  (d : finrank ℂ E = 2)
  (D : IsCompactDivisor s)

include D

example : finrank ℂ (moduleCohomology (divisorModule s K) 1) ≤
    finrank ℂ (K.cohomology 1) + finrank ℂ ((L.homLine K).cohomology 2) :=
  D.finrank_one_le_ambient K

include d

example (h : Subsingleton (K.cohomology 2)) : Subsingleton ((L.tensor K).cohomology 2) :=
  subsingleton_cohomology_two_of_twist d D.dense (L.picardClass_tensor K).symm h

example (h : (K.tensor L).intersectionNumber d L = 0) (hg : arithmeticGenus s = 1) :
    moduleIndex01 (K.tensor L).moduleSheaf + (finrank ℂ ((K.tensor L).cohomology 2) : ℤ) =
      moduleIndex01 K.moduleSheaf + (finrank ℂ (K.cohomology 2) : ℤ) := by
  rw [three_terms_tensor_section d D.dense,h,hg]
  norm_num

variable (hc : D.IsNumericallyConnected d) (hg : arithmeticGenus s = 1)

include hc hg

example (hz : ∀ j, (D.componentDivisor j).degree d K = 0)
    (hlt : finrank ℂ (K.cohomology 2) < finrank ℂ ((L.homLine K).cohomology 2)) (n : ℕ) :
    Nonempty (divisorStructureModule s ≅ divisorModule s (K.power n)) :=
  trivial_divisorModule_power (D.trivial_of_drop_two d K hc hg hz hlt) n

example (h : Nonempty (divisorStructureModule s ≅ divisorModule s K))
    (n : ℕ) (hz : Subsingleton ((L.homLine (K.power n)).cohomology 2)) :
    0 < finrank ℂ ((K.power n).cohomology 1) :=
  D.finrank_one_pos_of_trivial d _ hc hg (trivial_divisorModule_power h n) hz

end FullDivisorCohomology

section AlgebraicDimensionZeroAdjunction

open LineCocycle CategoryTheory

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  {ι : Type*} {F : LineCocycle E X ι} {s : F.sections}
  (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 0)
  (hs : s ≠ 0) (hF : 0 ≤ F.intersectionNumber hm.dimension F)
  {m : ℕ} (hp : 0 < m) {u : ((canonicalLine E X).power m).sections} (hu : u ≠ 0)

include hs in
example (hz : ∃ x, s.val x = 0) :
    Subsingleton (((canonicalLine E X).tensor F).Hom (canonicalLine E X)) :=
  subsingleton_hom_tensor_of_zero hs hz _

include hm ha hs hF hp hu

example (D : IsCompactDivisor s) (j : ↥(divisorComponents s)) :
    (D.componentDivisor j).degree hm.dimension ((canonicalLine E X).tensor F) = 0 :=
  hm.component_adjoint_degree_zero ha (kodairaDimension_ne_bot_iff_exists_section.mpr
    ⟨m,hp,u,hu⟩) hs hF D j

example (D : IsCompactDivisor s) (hc : D.IsNumericallyConnected hm.dimension)
    (hlt : finrank ℂ (((canonicalLine E X).tensor F).cohomology 2) <
      finrank ℂ ((canonicalLine E X).cohomology 2)) :
    Nonempty (divisorStructureModule s ≅
      divisorModule s (((canonicalLine E X).tensor F).power (↑(m + 1 : ℕ)))) :=
  hm.trivial_adjoint_powers_of_drop ha
    (kodairaDimension_ne_bot_iff_exists_section.mpr ⟨m,hp,u,hu⟩) hs hF D hc hlt _

example (D : IsCompactDivisor s) (hc : D.IsNumericallyConnected hm.dimension)
    (h₂ : 0 < finrank ℂ ((canonicalLine E X).cohomology 2))
    (hle : finrank ℂ ((canonicalLine E X).cohomology 1) ≤ finrank ℂ ((canonicalLine E X).cohomology 2))
    (hz : Subsingleton (((canonicalLine E X).tensor F).cohomology 2)) :
    Nontrivial (canonicalLine E X).sections := by
  obtain ⟨t,ht⟩ := hm.exists_canonical_section_of_adjoint_vanishing ha hs hF hp hu D hc h₂ hle hz
  exact nontrivial_of_ne t 0 ht

end AlgebraicDimensionZeroAdjunction

section AlgebraicDimensionZeroObstruction

open LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 0)
  (h₂ : finrank ℂ ((canonicalLine E X).cohomology 2) = 1)

include hm ha h₂

example {s : ((canonicalLine E X).power 1).sections} (hs : s ≠ 0)
    (hz : ∃ x, s.val x = 0) (hq : finrank ℂ ((canonicalLine E X).cohomology 1) = 0) :
    ∃ (μ : Type) (A : LineCocycle E X μ), 0 < finrank ℂ (A.cohomology 2) ∧
      Subsingleton (A.Hom (canonicalLine E X)) := by
  have hb := (canonicalLine E X).finrank_sections_le_one_of_algebraicDimension_zero ha
  obtain ⟨_,F,_,_,_,_,_,hpos,h0⟩ := hm.exists_adjoint_obstruction ha
    (by omega) (by omega) (m := 1) (by decide) hs hz
  exact ⟨_,(canonicalLine E X).tensor F,hpos,h0⟩

example (hk : kodairaDimension E X ≠ ⊥) (hg : finrank ℂ (canonicalLine E X).sections = 0)
    (hq : finrank ℂ ((canonicalLine E X).cohomology 1) = 1) :
    (canonicalLine E X).IsTorsion ∨ ∃ (μ : Type) (A : LineCocycle E X μ),
      finrank ℂ (A.Hom (canonicalLine E X)) < finrank ℂ (A.cohomology 2) :=
  hm.torsion_or_top_degree_discrepancy ha (by omega) (by omega) hk

end AlgebraicDimensionZeroObstruction

section MeromorphicFiniteCover

open meromorphicFunctions

variable {E : Type*} {M N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ,E) ∞ N] {p : M → N}
  {d : ℕ}
  [ConnectedSpace M] [ConnectedSpace N]
  (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p)

example (x : M) (a : holomorphicGerms E (p x)) :
    meromorphicGerms.pullbackEquiv (hp x) (holomorphicGerms.toFraction E (p x) a) =
      holomorphicGerms.toFraction E x (holomorphicGerms.pullback (hp x).contMDiffAt a) :=
  meromorphicGerms.pullbackEquiv_toFraction (hp x) a

example (h : Function.Surjective p) (x : M) (f : meromorphicFunctions E N) :
    meromorphicGerms.pullbackEquiv (hp x) (f.val (p x)) =
      (pullback hp.contMDiff h f).val x :=
  meromorphicGerms.pullbackEquiv_eq_of_isPullback (hp x)
    (isPullback_pullback hp.contMDiff h f)

example (u : meromorphicFunctions E M) (x : M) :
    meromorphicGerms.pullbackEquiv (hp x) (sheetGerm hp u (y := p x) ⟨x, rfl⟩) = u.val x :=
  pullbackEquiv_sheetGerm hp u x

example (e e' : ∀ z, Fin d ≃ {x : M // p x = z}) (u : meromorphicFunctions E M) :
    sheetPolynomialFamily hp u e = sheetPolynomialFamily hp u e' :=
  sheetPolynomialFamily_eq hp u e e'

example (hs : HasLocalSheets E p 5) (h : Function.Surjective p) (u : meromorphicFunctions E M) :
    ∃ P : Polynomial (meromorphicFunctions E N), P.Monic ∧ P.natDegree = 5 ∧
      P.eval₂ (pullback hp.contMDiff h).toRingHom u = 0 :=
  exists_monic_eval₂_pullback hp hs u h

example (hs : HasLocalSheets E p d) (h : Function.Surjective p) :
    (pullback hp.contMDiff h).toRingHom.IsIntegral :=
  hs.isIntegral_meromorphicPullback hp h

include hp in
example (hs : HasLocalSheets E p d) (h : Function.Surjective p)
    (ha : algebraicDimension E M = 0) : algebraicDimension E N = 0 :=
  (hs.algebraicDimension_eq hp h).symm.trans ha

include hp in
example [CompactSpace M] [T2Space M] [T2Space N] (ha : algebraicDimension E N = 0)
    (u : meromorphicFunctions E M) : ∃ c : ℂ, algebraMap ℂ _ c = u := by
  have ha' := (algebraicDimension_eq_of_compact_localDiffeomorph hp).trans ha
  exact (algebraicDimension_eq_zero_iff E M).mp ha' u

end MeromorphicFiniteCover

section AlgebraicDimensionZeroCovers

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  (ha : algebraicDimension E X = 0) (d : finrank ℂ E = 2)

include ha in
example : ¬ IsEllipticSurface E X :=
  not_isEllipticSurface_of_algebraicDimension_zero ha

include ha in
example : ¬ IsSecondaryKodairaSurface E X :=
  fun h ↦ not_isKodairaSurface_of_algebraicDimension_zero ha (.inr h)

include d ha in
example (h : HasTorusCover E X) : IsComplexTorus E X :=
  (hasTorusCover_iff_of_algebraicDimension_le_one d (by simp [ha])).mp h

include d ha in
example {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [ConnectedSpace Y]
    [CompactSpace Y] [T2Space Y] {p : Y → X}
    (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p) (h : IsComplexTorus E Y) :
    canonicalOrder E X = 1 :=
  ((isComplexTorus_iff_of_cover_of_algebraicDimension_le_one d
    (by simp [ha]) hp).mp h).canonicalOrder_eq_one

include d ha in
example (ht : canonicalOrder E X = 3) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      IsCoveringMap p ∧ (∀ x, Nat.card {y : Y // p y = x} = 3) ∧
      canonicalOrder E Y = 1 ∧ algebraicDimension E Y = 0 ∧ ¬ IsComplexTorus E Y := by
  obtain ⟨Y,t,c,m,hY,p,_,_,hc,_,_,hn,_,ho,ha',_,_,hT⟩ :=
    exists_canonical_cover_of_algebraicDimension_zero d ha (by omega)
  refine ⟨Y,t,c,m,hY,p,hc,fun x ↦ (hn x).trans ht,ho,ha',fun h ↦ ?_⟩
  have he := (hT.mp h).canonicalOrder_eq_one
  omega

include ha in
example (hm : IsMinimalSurface E X) (hq : finrank ℂ (holomorphicCohomology E X 1) = 0)
    (hg : finrank ℂ (canonicalLine E X).sections = 1)
    (h₁ : finrank ℂ ((canonicalLine E X).cohomology 1) = 0)
    (h₂ : finrank ℂ ((canonicalLine E X).cohomology 2) = 1) (h : ¬ IsK3Surface E X) :
    ∃ (μ : Type) (A : LineCocycle E X μ),
      finrank ℂ (A.Hom (canonicalLine E X)) < finrank ℂ (A.cohomology 2) :=
  (hm.k3_or_top_degree_discrepancy ha (by omega) hq (by omega)).resolve_left h

include ha in
example (hm : IsMinimalSurface E X) (hb : firstBettiNumber X = 1)
    (hg : finrank ℂ (canonicalLine E X).sections = 0)
    (h₁ : finrank ℂ ((canonicalLine E X).cohomology 1) = 1)
    (h₂ : finrank ℂ ((canonicalLine E X).cohomology 2) = 1)
    (h : ¬ IsClassVII E X) (hz : canonicalOrder E X = 0) :
    ∃ (μ : Type) (A : LineCocycle E X μ),
      finrank ℂ (A.Hom (canonicalLine E X)) < finrank ℂ (A.cohomology 2) := by
  rcases (hm.classVII_or_cyclic_cover_or_top_degree_discrepancy ha (by omega)
    (by omega) hb hg).resolve_left h with ⟨_,_,_,_,_,_,_,_,_,_,_,_,hn,_⟩ | he
  · omega
  exact he

end AlgebraicDimensionZeroCovers

section IndependentPeriodsInDimensionZero

open CategoryTheory ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [CompactSpace X] [T2Space X]
  (ha : algebraicDimension E X = 0)

example (t : Hs (GX (TopCat.of X) ℤ) 1) :
    rationalToHolomorphic E X 1
      (RationalCohomology.ofIntegralSheaf (locallyContractible_of_real_model E X) 1 t) =
      integralHolomorphicClass E X 1 t :=
  rationalToHolomorphic_ofIntegralSheaf E _ 1 t

include ha

example {x y : Hs (GX (TopCat.of X) ℤ) 1}
    (he : (-Complex.I) • integralHolomorphicClass E X 1 x = integralHolomorphicClass E X 1 y) :
    x = 0 ∧ y = 0 :=
  integral_periods_eq_zero_of_im_ne_zero ha (by simp) he

example {x y : RationalCohomology X 1}
    (he : Complex.I • rationalToHolomorphic E X 1 x = rationalToHolomorphic E X 1 y) :
    x = 0 ∧ y = 0 :=
  rational_periods_eq_zero_of_im_ne_zero ha (by simp) he

example {x y : RationalCohomology X 1} (hi : LinearIndependent ℚ ![x,y]) :
    LinearIndependent ℂ ![rationalToHolomorphic E X 1 x, rationalToHolomorphic E X 1 y] := by
  have h := linearIndependent_pair_rationalToHolomorphic ha hi
  simpa only [linearIndependent_fin2, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] using h

example (hb : firstBettiNumber X = 3) :
    2 ≤ finrank ℂ (holomorphicCohomology E X 1) :=
  two_le_irregularity_of_algebraicDimension_zero ha (by rw [hb]; norm_num)

example (hq : finrank ℂ (holomorphicCohomology E X 1) = 1) :
    firstBettiNumber X ≤ 1 :=
  firstBettiNumber_le_one_of_irregularity_le_one ha hq.le

example (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    {v : Fin 2 → RationalCohomology X 1} (hv : LinearIndependent ℚ v)
    {V : Type} [AddCommGroup V] [Module ℂ V] (f : V →ₗ[ℂ] holomorphicCohomology E X 1)
    (hlift : ∀ i, rationalToHolomorphic E X 1 (v i) ∈ LinearMap.range f) :
    Function.Surjective f := by
  apply LinearMap.range_eq_top.mp
  rw [eq_top_iff, ← span_pair_rationalToHolomorphic ha hq hv]
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hlift)

end IndependentPeriodsInDimensionZero

section FullPeriodColumns

open CategoryTheory ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V]

example (b : Basis (Fin 4) ℝ V) (c : Basis (Fin 2) ℂ V) (j : Fin 2) :
    (∑ i, periodCoordinates b c i j • b i) = 0 := sum_periodCoordinates_smul b c j

example (b : Basis (Fin 4) ℝ V) (c : Basis (Fin 2) ℂ V) :
    LinearIndependent ℝ (periodCoordinates b c) := linearIndependent_periodCoordinates b c

example (b : Basis (Fin 4) ℝ (Fin 2 → ℂ)) (n : Fin 4 → ℤ) :
    periodColumns b n ∈ Submodule.span ℤ (Set.range b) := periodColumns_mem b n

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [PreconnectedSpace X] [T2Space X] [CompactSpace X]

example (b : Basis (Fin 4) ℝ (Fin 2 → ℂ)) (j : Fin 2)
    (x : Fin 4 → Hs (GX (TopCat.of X) ℤ) 1)
    (h : (∑ i, b i j • integralHolomorphicClass E X 1 (x i)) = 0) :
    constantHolomorphicClass E X (columnCoordinate b j) 1 (integralTupleClass x) = 0 :=
  vanishing_columnCoordinate b x j h

example (hb : 3 ≤ firstBettiNumber X) :
    ∃ x : Fin 3 → Hs (GX (TopCat.of X) ℤ) 1,
      LinearIndependent ℝ (fun i ↦ integralHolomorphicClass E X 1 (x i)) :=
  exists_independent_integral_periods E (by simpa using hb)

example [FiniteDimensional ℂ E] (hq : finrank ℂ (holomorphicCohomology E X 1) = 1)
    (hb : 2 ≤ firstBettiNumber X) :
    ∃ (x : Fin 2 → Hs (GX (TopCat.of X) ℤ) 1) (b : Basis (Fin 2) ℝ (Fin 1 → ℂ)),
      LinearIndependent ℝ (fun i ↦ integralHolomorphicClass E X 1 (x i)) ∧
      ∀ j, (∑ i, b i j • integralHolomorphicClass E X 1 (x i)) = 0 :=
  exists_full_period_basis E hq (by simpa using hb)

example [FiniteDimensional ℂ E] (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (hb : 4 ≤ firstBettiNumber X) :
    ∃ (b : Basis (Fin 4) ℝ (Fin 2 → ℂ))
        (u : Hs (GX (TopCat.of X) (Fin 4 → ℤ)) 1),
        (∀ j, constantHolomorphicClass E X (columnCoordinate b j) 1 u = 0) ∧
        ∀ f : (Fin 2 → ℂ) →ₗ[ℝ] ℝ,
          constantHolomorphicClass E X
            (Complex.ofRealHom.toAddMonoidHom.comp
              (f.toAddMonoidHom.comp (periodColumns b).toAddMonoidHom)) 1 u = 0 → f = 0 :=
  exists_full_period_class hq (by norm_num; exact hb)

end FullPeriodColumns

section PeriodLifts

open CategoryTheory TopologicalSpace ANNS.ChapterII ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U : X → Opens X} {P : Type} [AddCommGroup P]

example (k : P →+ ℂ) (hu : iSup U = ⊤) (z : A (GX (TopCat.of X) P) U 1)
    (hz : d (GX (TopCat.of X) P) U 1 z = 0)
    (h : constantHolomorphicClass E X k 1 (kappa (GX (TopCat.of X) P) 1 hu (cl z hz)) = 0) :
    ∃ g : X → X → ℂ, (∀ i x, x ∈ U i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (g i) x) ∧
      ∀ i j x, x ∈ U i → x ∈ U j → k (Transition.value z i j x) = g j x - g i x :=
  (constantHolomorphicClass_eq_zero_iff_primitive k hu z hz).mp h

example (k : P →+ ℂ) (hu : iSup U = ⊤) (z : A (GX (TopCat.of X) P) U 1)
    (hz : d (GX (TopCat.of X) P) U 1 z = 0)
    (g : X → X → ℂ) (hg : ∀ i x, x ∈ U i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (g i) x)
    (he : ∀ i j x, x ∈ U i → x ∈ U j → k (Transition.value z i j x) = g j x - g i x) :
    constantHolomorphicClass E X k 1 (kappa (GX (TopCat.of X) P) 1 hu (cl z hz)) = 0 :=
  (constantHolomorphicClass_eq_zero_iff_primitive k hu z hz).mpr ⟨g, hg, he⟩

variable [FiniteDimensional ℂ E] [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  (hq : finrank ℂ (holomorphicCohomology E X 1) = 2) (hb : 4 ≤ firstBettiNumber X)

include hq hb

example :
    ∃ (b : Basis (Fin 4) ℝ (Fin 2 → ℂ)) (U : X → Opens X)
        (g : X → X → Fin 2 → ℂ), (∀ i, i ∈ U i) ∧
      (∀ i j x, x ∈ U i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ g i y j) x) ∧
      (∀ i k x, x ∈ U i → x ∈ U k → g k x - g i x ∈ Submodule.span ℤ (Set.range b)) :=
  let ⟨b,U,g,hU,hg,hl,_⟩ := exists_full_period_lifts hq (by norm_num; exact hb)
  ⟨b,U,g,hU,hg,hl⟩

example : ∃ (U : X → Opens X) (g : X → X → Fin 2 → ℂ), (∀ i, i ∈ U i) ∧
    ∀ f : (Fin 2 → ℂ) →ₗ[ℝ] ℝ, (∀ i x, x ∈ U i →
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ (f (g i y) : ℂ)) x) → f = 0 :=
  let ⟨_,U,g,hU,_,_,hs⟩ := exists_full_period_lifts hq (by norm_num; exact hb)
  ⟨U,g,hU,hs⟩

end PeriodLifts

section PeriodForms

open TopologicalSpace Filter holomorphicOneForms
open scoped Topology

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

example {u : X → ℂ} {x : X}
    (h : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ u y ∧ mvfderiv 𝓘(ℂ,E) u y = 0) :
    ∀ᶠ y in 𝓝 x, u y = u x :=
  eventually_eq_of_mvfderiv_zero h

example (b : Basis (Fin 4) ℝ (Fin 2 → ℂ))
    (U : X → Opens X) (g : X → X → Fin 2 → ℂ) (hU : ∀ i, i ∈ U i)
    (hg : ∀ i j x, x ∈ U i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ g i y j) x)
    (hl : ∀ i k x, x ∈ U i → x ∈ U k → g k x - g i x ∈ Submodule.span ℤ (Set.range b)) :
    ∃ α : Fin 2 → holomorphicOneForms E X, ∀ i j x, x ∈ U i →
      (α j).val x = mvfderiv 𝓘(ℂ,E) (fun y ↦ g i y j) x :=
  exists_differential_of_lattice_lifts hU hg hl

example {q : ℕ} (hq : finrank ℂ (holomorphicCohomology E X 1) = q)
    (hb : ((2 * q : ℕ) : ℕ∞) ≤ firstBettiNumber X) :
    ∃ α : Fin q → holomorphicOneForms E X, LinearIndependent ℂ α := by
  obtain ⟨_,_,_,α,_,_,_,_,hα⟩ := exists_independent_period_lifts hq hb
  exact ⟨α,hα⟩

variable (ha : algebraicDimension E X = 0)

include ha

example (e : Basis (Fin 2) ℂ E) {α : Fin 2 → holomorphicOneForms E X}
    (hα : LinearIndependent ℂ α) : wedge e (α 0) (α 1) ≠ 0 :=
  wedge_ne_zero_of_linearIndependent ha e hα

example (e : Basis (Fin 2) ℂ E) (ht : canonicalOrder E X = 1)
    {α : Fin 2 → holomorphicOneForms E X} (hα : LinearIndependent ℂ α) (x : X) :
    (α 0).val x (e 0) * (α 1).val x (e 1) ≠ (α 0).val x (e 1) * (α 1).val x (e 0) :=
  sub_ne_zero.mp (wedge_nowhere_zero_of_linearIndependent ha e (by omega) hα x)

example (d : finrank ℂ E = 2) (hq : finrank ℂ (holomorphicCohomology E X 1) = 3)
    (hb : 6 ≤ firstBettiNumber X) : False := by
  have := irregularity_le_two_of_full_periods ha d hq (by norm_num; exact hb)
  omega

example (d : finrank ℂ E = 2) (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (hb : firstBettiNumber X = 4) : ∃ s : canonicalPower E X 1, s ≠ 0 :=
  exists_canonical_section_of_full_periods ha d hq hb.ge

end PeriodForms

section FullPeriodTorus

open TopologicalSpace Filter
open scoped Topology

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

example (e : Basis (Fin 2) ℂ E) {g : X → Fin 2 → ℂ} {x : X}
    (h : ∀ᶠ y in 𝓝 x, ∀ j, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun w ↦ g w j) y)
    (hw : planeWedge e (mvfderiv 𝓘(ℂ,E) (fun y ↦ g y 0) x).toLinearMap
      (mvfderiv 𝓘(ℂ,E) (fun y ↦ g y 1) x).toLinearMap ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ, Fin 2 → ℂ) ∞ g x :=
  isLocalDiffeomorphAt_of_planeWedge e h hw

example {U : X → Opens X} (b : Basis (Fin 4) ℝ E) (g : X → X → E)
    (hU : ∀ i, i ∈ U i)
    (hg : ∀ i, IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (g i) i)
    (hl : ∀ i k x, x ∈ U i → x ∈ U k → g k x - g i x ∈ Submodule.span ℤ (Set.range b)) :
    IsComplexTorus E X :=
  isComplexTorus_of_lattice_lifts (ContinuousLinearEquiv.refl ℂ E) b g hU hg hl

variable (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)

include d ha

example (ht : canonicalOrder E X = 1) (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (hb : firstBettiNumber X = 4) : IsComplexTorus E X :=
  isComplexTorus_of_algebraicDimension_zero_of_full_periods d ha (by omega) hq hb.ge

example (ht : 0 < canonicalOrder E X) (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 2)
    (hb : 4 ≤ firstBettiNumber X) : canonicalOrder E X = 1 :=
  ((isComplexTorus_iff_of_irregularity_le_two d ha hq).mpr ⟨ht,hb⟩).canonicalOrder_eq_one

example (ht : 0 < canonicalOrder E X) (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 2)
    (hb : 4 ≤ firstBettiNumber X) : firstBettiNumber X = 4 :=
  ((isComplexTorus_iff_of_irregularity_le_two d ha hq).mpr ⟨ht,hb⟩).firstBettiNumber_surface d

example (ht : 1 < canonicalOrder E X) (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 2) :
    firstBettiNumber X < 4 := by
  by_contra! hb
  have h := (isComplexTorus_iff_of_irregularity_le_two d ha hq).mpr ⟨by omega,hb⟩
  exact ht.ne h.canonicalOrder_eq_one.symm

end FullPeriodTorus

section RationalCupInDimensionThree

variable {U W : Type} [AddCommGroup U] [Module ℚ U] [AddCommGroup W] [Module ℚ W]
  {F : U →ₗ[ℚ] U →ₗ[ℚ] W} (e : Basis (Fin 3) ℚ U) (h : F.IsAlt)

include h in
example (b c : ℚ) :
    F ((2 : ℚ) • e 0 - b • e 2) (e 1 - (c / 2) • e 2) =
      (2 : ℚ) • F (e 0) (e 1) + b • F (e 1) (e 2) + c • F (e 2) (e 0) :=
  alternating_three_product e h (by norm_num) b c

include h in
example (he : F (e 1) (e 2) + F (e 2) (e 0) = 0) :
    ∃ v : Fin 2 → U, LinearIndependent ℚ v ∧ F (v 0) (v 1) = 0 :=
  exists_pair_of_three_product_relation e h 0 1 1 (by simp) (by simpa using he)

include h in
example (he : ¬ LinearIndependent ℚ ![F (e 0) (e 1), F (e 1) (e 2), F (e 2) (e 0)]) :
    ∃ v : Fin 2 → U, LinearIndependent ℚ v ∧ F (v 0) (v 1) = 0 :=
  exists_pair_of_dependent_cyclic_products e h he

variable {X : Type} [TopologicalSpace X]

example (x : RationalCohomology X 1) : rationalCup X 1 1 x x = 0 :=
  (isAlt_rationalCup_one X).self_eq_zero x

example (hb : firstBettiNumber X = 3) :
    Nonempty (Basis (Fin 3) ℚ (RationalCohomology X 1)) :=
  nonempty_rationalCohomology_basis_of_bettiNumber (by simpa using hb)

example (hb : firstBettiNumber X = 3) (S : Submodule ℚ (RationalCohomology X 2))
    [FiniteDimensional ℚ S] (hd : finrank ℚ S ≤ 2)
    (hs : ∀ x y, rationalCup X 1 1 x y ∈ S) :
    ∃ v : Fin 2 → RationalCohomology X 1, LinearIndependent ℚ v ∧
      rationalCup X 1 1 (v 0) (v 1) = 0 :=
  exists_pair_of_rationalCup_span_lt_three hb S (by omega) hs

example (b : Basis (Fin 3) ℚ (RationalCohomology X 1))
    (a c : ℂ) (he : ∀ z : IntegralHomology X 2, let w := IntegralHomology.toRational X 2 z
      RationalCohomology.periods X 2 (rationalCup X 1 1 (b 0) (b 1)) w • (1 : ℂ) +
      RationalCohomology.periods X 2 (rationalCup X 1 1 (b 1) (b 2)) w • a +
      RationalCohomology.periods X 2 (rationalCup X 1 1 (b 2) (b 0)) w • c = 0) :
    ∃ v : Fin 2 → RationalCohomology X 1, LinearIndependent ℚ v ∧
      rationalCup X 1 1 (v 0) (v 1) = 0 :=
  exists_pair_of_evaluated_rationalCup_relation b 1 a c (.inl one_ne_zero) he

end RationalCupInDimensionThree

section ConjugatePeriods

open scoped ComplexConjugate

example {u v : Fin 3 → ℂ} (hi : LinearIndependent ℂ ![u,v])
    (h₀ : u 0 * v 1 = u 1 * v 0) (h₁ : u 1 * v 2 = u 2 * v 1) :
    u 2 * v 0 ≠ u 0 * v 2 :=
  sub_ne_zero.mp ((exists_ne_zero_minor_three hi).resolve_left (by simp [h₀]) |>.resolve_left
    (by simp [h₁]))

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] [T2Space X]
  (e : Basis (Fin 3) ℚ (RationalCohomology X 1))

omit [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
    [CompactSpace X] [T2Space X] in
example {u v : Fin 3 → ℝ} (hi : LinearIndependent ℝ ![u,v])
    (he : ∀ z : IntegralHomology X 2, (∑ i, ∑ j, RationalCohomology.periods X 2
      (rationalCup X 1 1 (e i) (e j)) (IntegralHomology.toRational X 2 z) • (u i * v j)) = 0) :
    ∃ w : Fin 2 → RationalCohomology X 1, LinearIndependent ℚ w ∧
      rationalCup X 1 1 (w 0) (w 1) = 0 :=
  exists_pair_of_rationalCup_relation_over_field e hi he

example [PreconnectedSpace X] (hq : finrank ℂ (holomorphicCohomology E X 1) = 2) :
    ∃ u : Fin 3 → ℂ, u ≠ 0 ∧ (∑ i, u i • rationalToHolomorphic E X 1 (e i)) = 0 ∧
      LinearIndependent ℂ ![u,fun i ↦ conj (u i)] :=
  exists_independent_conjugate_relation e.linearIndependent (by simp [hq])

omit [FiniteDimensional ℂ E] in
example [PreconnectedSpace X] {u : Fin 3 → ℂ} (hn : u ≠ 0)
    (hu : (∑ i, u i • rationalToHolomorphic E X 1 (e i)) = 0)
    (he : ∀ z : IntegralHomology X 2, (∑ i, ∑ j, RationalCohomology.periods X 2
        (rationalCup X 1 1 (e i) (e j)) (IntegralHomology.toRational X 2 z) •
          (u i * conj (u j))) = 0) :
    ∃ w : Fin 2 → RationalCohomology X 1, LinearIndependent ℚ w ∧
      rationalCup X 1 1 (w 0) (w 1) = 0 :=
  exists_pair_of_zero_conjugate_period e hn hu he

example [ConnectedSpace X] (ha : algebraicDimension E X = 0)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (hc : ∀ w : Fin 2 → RationalCohomology X 1, LinearIndependent ℚ w →
      rationalCup X 1 1 (w 0) (w 1) ≠ 0) :
    ∃ u : Fin 3 → ℂ, u ≠ 0 ∧ (∑ i, u i • rationalToHolomorphic E X 1 (e i)) = 0 ∧
      LinearIndependent ℂ ![u,fun i ↦ conj (u i)] ∧
      ∃ z : IntegralHomology X 2, (∑ i, ∑ j, RationalCohomology.periods X 2
        (rationalCup X 1 1 (e i) (e j)) (IntegralHomology.toRational X 2 z) •
          (u i * conj (u j))) ≠ 0 := by
  refine (exists_basis_zero_cup_or_conjugate_period e ha hq).resolve_left ?_
  rintro ⟨w,hw,h,_,_⟩
  exact hc w hw h

end ConjugatePeriods

section RationalCupOnSimplices

open CategoryTheory ANNS.AlgebraicTopology
open ANNS.Integral.ChainCohomology ANNS.Integral.SimplicialCochains
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Simplicial
open HomologicalComplex
open ComplexGeometry.Singular

variable {X : Type} [TopologicalSpace X] (n : ℕ)

example (x : RationalCohomology X n) :
    rationalCohomologyEquiv X n (rationalCochainCoordinates X n x) = rationalCochainEquiv X n x :=
  rationalCohomologyEquiv_coordinates X n x

example (φ : (rationalCochains X).cycles n) (s : (singularSet X) _⦋n⦌) :
    (rationalCocycle φ).val s = ((rationalCochains X).iCycles n φ).hom
      ((singularSet X).ιChainComplex (R := ModuleCat.of ℚ ℚ) s 1) :=
  rationalCocycle_apply φ s

example (φ : (rationalCochains X).cycles n) :
    ordinaryClass (TopCat.of X) ℚ n (rationalCocycle φ) =
      rationalCochainEquiv X n ((rationalCochains X).homologyπ n φ) :=
  ordinaryClass_rationalCocycle φ

example (a b : (rationalCochains X).cycles 1) (s : (singularSet X) _⦋2⦌) :
    (rationalCocycle (rationalCupCycles a b)).val s =
      (rationalCocycle a).val ((singularSet X).δ 2 s) *
      (rationalCocycle b).val ((singularSet X).δ 0 s) :=
  rationalCocycle_cup_one a b s

example {A : Type} [AddCommGroup A] (a : SC (G := A) (singularSet X) 1)
    (h : ordinaryClass (TopCat.of X) A 1 a = 0) :
    ∃ v : Cochain (singularSet X) A 0, differential (singularSet X) A 0 v = a.val :=
  exists_cochain_of_ordinaryClass_zero a h

example (x : RationalCohomology X 1) :
    ∃ (a b : SC (G := ℚ) (singularSet X) 1) (w : Cochain (singularSet X) ℚ 1),
      ordinaryClass (TopCat.of X) ℚ 1 a = ordinaryClass (TopCat.of X) ℚ 1 b ∧
      ∀ s, differential (singularSet X) ℚ 1 w s =
        a.val ((singularSet X).δ 2 s) * b.val ((singularSet X).δ 0 s) := by
  obtain ⟨a,b,w,ha,hb,hw⟩ := exists_cochain_of_rationalCup_zero ((isAlt_rationalCup_one X).self_eq_zero x)
  exact ⟨a,b,w,ha.trans hb.symm,hw⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

example (ha : algebraicDimension E X = 0)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    {v : Fin 2 → RationalCohomology X 1} (hv : LinearIndependent ℚ v)
    (hc : rationalCup X 1 1 (v 0) (v 1) = 0) :
    ∃ (z : Fin 2 → SC (G := ℚ) (singularSet X) 1) (w : Cochain (singularSet X) ℚ 1),
      LinearIndependent ℂ (fun i ↦ singularToHolomorphic E X (Rat.castHom ℂ).toAddMonoidHom 1
        (ordinaryClass (TopCat.of X) ℚ 1 (z i))) ∧
      ∀ s, differential (singularSet X) ℚ 1 w s =
        (z 0).val ((singularSet X).δ 2 s) * (z 1).val ((singularSet X).δ 0 s) := by
  obtain ⟨z,w,hi,_,hw⟩ := exists_spanning_cocycles_of_rationalCup_zero ha hq hv hc
  exact ⟨z,w,hi,hw⟩

end RationalCupOnSimplices

section TwistedEdgeCocycles

open CategoryTheory TopologicalSpace ANNS.ChapterII
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open ANNS.Integral.SimplicialCochains
open scoped Simplicial
open ComplexGeometry.Singular

section

variable {X : Type} [TopologicalSpace X]
  (a b : SC (G := ℚ) (singularSet X) 1) (w : Cochain (singularSet X) ℚ 1)
  (hw : ∀ s, differential (singularSet X) ℚ 1 w s =
    a.val ((singularSet X).δ 2 s) * b.val ((singularSet X).δ 0 s))

example [ContractibleSpace X] :
    ∃ g : X → ℚ, ∀ s, g (edgeEquiv X s 1) - g (edgeEquiv X s 0) = a.val s :=
  exists_edgePrimitive a

include hw in
example (U : Set X) [ContractibleSpace U] :
    ∃ g k l : X → ℚ, IsEdgePrimitiveOn U a.val g ∧ IsEdgePrimitiveOn U b.val k ∧
      IsEdgePrimitiveOn U (fun s ↦ w s - g (edgeEquiv X s 0) * b.val s) l :=
  exists_cup_primitives a b w hw U

example [LocallyPathConnectedSpace X] {U V : Opens X} {f g : X → ℚ}
    (hf : IsEdgePrimitiveOn U a.val f) (hg : IsEdgePrimitiveOn V a.val g) :
    IsLocallyConstant (fun x : ↥(U ⊓ V) ↦ g x - f x) :=
  IsEdgePrimitiveOn.isLocallyConstant_sub inf_le_left inf_le_right hf hg

end

section

variable {X : TopCat.{0}} {ι : Type} {U : ι → Opens X} [LocallyPathConnectedSpace X]
  (a b : SC (G := ℚ) (singularSet X) 1) (w : Cochain (singularSet X) ℚ 1)
  (hw : ∀ s, differential (singularSet X) ℚ 1 w s =
    a.val ((singularSet X).δ 2 s) * b.val ((singularSet X).δ 0 s))

example {x : A (GX X ℚ) U 1} (hx : d (GX X ℚ) U 1 x = 0) :
    ∃ c, IsTwistedLift x x c :=
  exists_twistedLift_self hx

example (hU : iSup U = ⊤) {f : ι → X → ℚ} (hf : ∀ i, IsEdgePrimitiveOn (U i) a.val (f i)) :
    toSingular hU ℚ 1 (cl (edgeCech hf) (edgeCech_closed hf)) = -ordinaryClass X ℚ 1 a :=
  toSingular_edgeCech hf hU

include hw in
example (hU : iSup U = ⊤) (h : ∀ i, ContractibleSpace ↥(U i)) :
    ∃ (x y : A (GX X ℚ) U 1) (hx : d (GX X ℚ) U 1 x = 0) (hy : d (GX X ℚ) U 1 y = 0),
      toSingular hU ℚ 1 (cl x hx) = -ordinaryClass X ℚ 1 a ∧
      toSingular hU ℚ 1 (cl y hy) = -ordinaryClass X ℚ 1 b ∧
      ∃ c, IsTwistedLift x y c :=
  exists_twistedLift_of_primitive a b w hw hU h

end

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

example (ha : algebraicDimension E X = 0)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    {v : Fin 2 → RationalCohomology X 1} (hv : LinearIndependent ℚ v)
    (hc : rationalCup X 1 1 (v 0) (v 1) = 0) :
    ∃ (U : X → Opens X) (hU : iSup U = ⊤) (x y : A (GX (TopCat.of X) ℚ) U 1)
      (hx : d (GX (TopCat.of X) ℚ) U 1 x = 0) (hy : d (GX (TopCat.of X) ℚ) U 1 y = 0),
      LinearIndependent ℂ ![rationalCechClass E hU x hx, rationalCechClass E hU y hy] ∧
      Submodule.span ℂ (range ![rationalCechClass E hU x hx, rationalCechClass E hU y hy]) = ⊤ ∧
      (∃ c, IsTwistedLift x x c) ∧ ∃ c, IsTwistedLift x y c :=
  exists_twisted_cech_basis ha hq hv hc

end TwistedEdgeCocycles

section RationalExtensionFrames

open CategoryTheory TopologicalSpace HolomorphicModule

variable {E : Type*} {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (T : RationalExtension X ι) {U V W : Opens X}
  {i j : ι}

example {p : X} (hi : p ∈ T.domain i) (hj : p ∈ T.domain j) :
    T.entry j i p = -T.entry i j p :=
  T.entry_swap hi hj

example (s : T.sections E V) {p : V}
    (hi : p.val ∈ T.domain i) (hj : p.val ∈ T.domain j) :
    T.first s.val i p = T.first s.val j p + T.entry i j p * (s.val p).2 :=
  T.first_change s.val hi hj

example (h : V ≤ T.domain i) (a b : HolomorphicFunction E V) :
    T.firstFunction h (T.inFrame h a b) = a ∧ T.secondFunction (T.inFrame h a b) = b :=
  ⟨T.firstFunction_inFrame h a b, T.secondFunction_inFrame h a b⟩

example (h : V ≤ T.domain i) (s : T.sections E V) :
    T.inFrame h (T.firstFunction h s) (T.secondFunction s) = s :=
  T.inFrame_first_second h s

example (h : V ≤ T.domain i) (s : onOpen (T.moduleSheaf E) V) :
    ∃ f : Fin 2 → HolomorphicFunction E V,
      (∑ j, f j • restrict (T.moduleSheaf E) h (T.frame E i j)) = s :=
  T.exists_frame_expansion h s

example (i : ι) : IsFreeTuple (T.frame E i) :=
  T.isFreeTuple_frame E i

example (p : X) :
    ∃ (V : Opens X) (_ : p ∈ V) (s : Fin 2 → onOpen (T.moduleSheaf E) V),
      IsFreeTuple s :=
  T.exists_isFreeTuple E p

end RationalExtensionFrames

section RationalExtensionQuotient

open CategoryTheory TopologicalSpace

variable {E : Type*} {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (T : RationalExtension X ι) {U V W : Opens X}

example : T.inclusion E ≫ T.projection E = 0 :=
  T.inclusion_projection E

example (s : T.sections E V) (hs : T.secondFunction s = 0) :
    ∃ g : HolomorphicFunction E V, T.axis g = s :=
  T.exists_axis_of_second_zero s hs

example : (T.shortComplex E).ShortExact :=
  T.shortExact E

variable [IsManifold 𝓘(ℂ,E) ∞ X]

example (s : T.sections E ⊤) (h : T.secondFunction s = 1) :
    rationalCechClass E T.cover T.cocycle T.closed = 0 :=
  T.class_zero_of_lift_one s h

example (hn : rationalCechClass E T.cover T.cocycle T.closed ≠ 0)
    (q : SheafOfModules.unit (holomorphicStructureSheaf E X) ⟶ T.moduleSheaf E) :
    q ≫ T.projection E ≠ 𝟙 _ :=
  T.projection_not_split hn q

variable [ConnectedSpace X] [CompactSpace X]

example (f : SheafOfModules.unit (holomorphicStructureSheaf E X) ⟶
    SheafOfModules.unit (holomorphicStructureSheaf E X)) :
    ∃ c : ℂ, f = scalarEnd _ c :=
  exists_eq_scalarEnd_unit f

example (hn : rationalCechClass E T.cover T.cocycle T.closed ≠ 0)
    (f : T.moduleSheaf E ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)) :
    ∃ c : ℂ, f = T.projection E ≫ scalarEnd _ c :=
  T.exists_scalar_factorization hn f

end RationalExtensionQuotient

section RationalExtensionCohomology

open TopologicalSpace CategoryTheory Opposite ANNS.ChapterII
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Singular
open HolomorphicModule Function

section

variable {E : Type*} {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (T : RationalExtension X ι) {U V W : Opens X}
  {y c : A (GX (TopCat.of X) ℚ) T.domain 1}
  (hy : d (GX (TopCat.of X) ℚ) T.domain 1 y = 0)
  (hc : IsTwistedLift (X := TopCat.of X) T.cocycle y c)

example :
    cm T.domain (additiveSheafMap (T.projection E)) 1 (T.liftCochain E y c) =
      cm T.domain (constantToHolomorphic E X (Rat.castHom ℂ).toAddMonoidHom) 1 y :=
  T.projection_liftCochain E y c

include hy hc

example (i j k : ι) (hi : W ≤ T.domain i) (hj : W ≤ T.domain j) (hk : W ≤ T.domain k) :
    edge (additiveSheaf (T.moduleSheaf E)).obj T.domain (T.liftCochain E y c) i j hi hj +
      edge (additiveSheaf (T.moduleSheaf E)).obj T.domain (T.liftCochain E y c) j k hj hk =
      edge (additiveSheaf (T.moduleSheaf E)).obj T.domain (T.liftCochain E y c) i k hi hk :=
  T.edge_liftCochain_add E hy hc i j k hi hj hk

example : d (additiveSheaf (T.moduleSheaf E)) T.domain 1 (T.liftCochain E y c) = 0 :=
  T.liftCochain_closed E hy hc

example :
    rationalCechClass E T.cover y hy ∈ LinearMap.range (moduleCohomologyMap 1 (T.projection E)) :=
  T.rationalCechClass_mem_range E hy hc

example (hs : Submodule.span ℂ (range ![rationalCechClass E T.cover T.cocycle T.closed,
      rationalCechClass E T.cover y hy]) = ⊤) :
    Surjective (moduleCohomologyMap 1 (T.projection E)) :=
  T.surjective_projection_one hy ⟨c,hc⟩ hs

end

section

variable {E : Type*} {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (T : RationalExtension X ι) {U V W : Opens X}
  {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E X))}

example (hS : S.ShortExact) (hs : Surjective (moduleCohomologyMap 1 S.g)) :
    Injective (moduleCohomologyMap 2 S.f) :=
  injective_moduleCohomologyMap_succ hS 1 hs

example (hS : S.ShortExact) (hz : Subsingleton (moduleCohomology S.X₁ 3)) :
    Surjective (moduleCohomologyMap 2 S.g) :=
  surjective_moduleCohomologyMap_of_subsingleton hS 2 hz

example [FiniteDimensional ℂ (holomorphicCohomology E X 2)]
    (hs : Surjective (moduleCohomologyMap 1 (T.projection E)))
    (hz : Subsingleton (holomorphicCohomology E X 3)) :
    finrank ℂ (moduleCohomology (T.moduleSheaf E) 2) =
      2 * finrank ℂ (holomorphicCohomology E X 2) :=
  T.finrank_two hs hz

end

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

example (ha : algebraicDimension E X = 0)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    {v : Fin 2 → RationalCohomology X 1} (hv : LinearIndependent ℚ v)
    (hc : rationalCup X 1 1 (v 0) (v 1) = 0) :
    ∃ T : RationalExtension X X, rationalCechClass E T.cover T.cocycle T.closed ≠ 0 ∧
      Surjective (moduleCohomologyMap 1 (T.projection E)) :=
  exists_extension_of_rationalCup_zero ha hq hv hc

example (ha : algebraicDimension E X = 0)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (hz : Subsingleton (holomorphicCohomology E X 3))
    {v : Fin 2 → RationalCohomology X 1} (hv : LinearIndependent ℚ v)
    (hc : rationalCup X 1 1 (v 0) (v 1) = 0) :
    ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
      (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)),
      (∀ p : X, ∃ (V : Opens X) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
      (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
      finrank ℂ (moduleCohomology N 2) = 2 * finrank ℂ (holomorphicCohomology E X 2) :=
  exists_rank_two_of_rationalCup_zero ha hq hz hv hc

end RationalExtensionCohomology

section SmallSecondBetti

open CategoryTheory TopologicalSpace ComplexGeometry.Singular HolomorphicModule

section

variable {X : Type} [TopologicalSpace X]

example (a b c d : (rationalCochains X).cycles 1) :
    rationalCocycle (rationalCupCycles (rationalCupCycles a b) (rationalCupCycles c d)) =
      rationalCocycle (rationalCupCycles a (rationalCupCycles (rationalCupCycles b c) d)) :=
  rationalCocycle_four_edges a b c d

example (x y z : RationalCohomology X 1) :
    rationalCup X 2 2 (rationalCup X 1 1 x y) (rationalCup X 1 1 y z) = 0 :=
  rationalCup_repeated_middle x y z

example (μ : RationalHomology X 4) (x y z : RationalCohomology X 1) :
    (TopCat.of X).singularCupPairing ℚ (show 2 + 2 = 4 from rfl) μ
      (rationalCup X 1 1 x y) (rationalCup X 1 1 y z) = 0 :=
  rationalCupPairing_repeated_middle μ x y z

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [T2Space X] [ChartedSpace E X] [CompactSpace X]
    (o : HomologicalOrientation X E 4) (h : finrank ℝ E = 4)
    (hb : firstBettiNumber X = 3) (hd : bettiNumber X 2 ≤ 5) :
    ∃ v : Fin 2 → RationalCohomology X 1, LinearIndependent ℚ v ∧
      rationalCup X 1 1 (v 0) (v 1) = 0 :=
  exists_pair_of_rationalCup_zero_of_betti_bounds o h hb hd

end

section

variable {K U W : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  {B : LinearMap.BilinForm K W} (hb : B.Nondegenerate)

include hb

example {v : Fin 3 → W} (h : ∀ i j, B (v i) (v j) = 0) (hi : LinearIndependent K v) :
    6 ≤ finrank K W :=
  twice_card_le_finrank_of_pairwise_zero hb h hi

example {F : U →ₗ[K] U →ₗ[K] W} (e : Basis (Fin 3) K U) (h : F.IsAlt)
    (hz : ∀ x y z, B (F x y) (F y z) = 0) (hd : finrank K W ≤ 5) :
    ∃ v : Fin 2 → U, LinearIndependent K v ∧ F (v 0) (v 1) = 0 :=
  exists_pair_of_isotropic_cyclic_products e h hb hz hd

end

variable {E : Type} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

example (h : finrank ℂ E = 2) (hb : firstBettiNumber X = 3)
    (he : letI := ComplexManifold.finiteCWType X 𝓘(ℂ,E) (n := ∞) (by simp)
      eulerChar X ≤ 1) :
    bettiNumber X 2 ≤ 5 :=
  betti_two_le_five_of_eulerChar h hb he

example (h : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (hz : Subsingleton (holomorphicCohomology E X 3))
    (hb : firstBettiNumber X = 3)
    (he : letI := ComplexManifold.finiteCWType X 𝓘(ℂ,E) (n := ∞) (by simp)
      eulerChar X ≤ 1) :
    ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
      (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)),
      (∀ p : X, ∃ (V : Opens X) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
      (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
      finrank ℂ (moduleCohomology N 2) = 2 * finrank ℂ (holomorphicCohomology E X 2) :=
  exists_rank_two_of_eulerChar h ha hq hz hb he

end SmallSecondBetti

section CurveParameterIndex

open Function CategoryTheory holomorphicGerms
open scoped moduleStalk

section

variable {k A B C : Type*} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
  {a : A →ₗ[k] A} {b : B →ₗ[k] B} {c : C →ₗ[k] C}
  {i : A →ₗ[k] B} {p : B →ₗ[k] C}
  (hi : i.comp a = b.comp i) (hp : p.comp b = c.comp p)

example (v : A) : quotientMapOfSquare hi (a.range.mkQ v) = b.range.mkQ (i v) :=
  quotientMapOfSquare_mk hi v

example (he : Exact i p) (hi₀ : Injective i) (hp₀ : Surjective p) (hb : Injective b) :
    ∃ δ : LinearMap.ker c →ₗ[k] (A ⧸ a.range),
      Injective δ ∧ Exact δ (quotientMapOfSquare hi) :=
  exists_injective_quotient_boundary hi hp he hi₀ hp₀ hb

example (he : Exact i p) (hi₀ : Injective i) (hp₀ : Surjective p) (hb : Injective b)
    [FiniteDimensional k (A ⧸ a.range)] [FiniteDimensional k (B ⧸ b.range)] :
    finrank k (C ⧸ c.range) + finrank k (A ⧸ a.range) =
      finrank k (B ⧸ b.range) + finrank k c.ker :=
  (finiteDimensional_quotient_index hi hp he hi₀ hp₀ hb).2.2

end

section

variable {k R M : Type*} [Field k] [CommRing R] [Algebra k R] [IsDomain R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  (ε : R →ₐ[k] k) {t : R} (ht : ∀ u, t ∣ u ↔ ε u = 0)

example {I : Type*} [Fintype I] (e : Basis I R M) :
    (basisSpecialization e ε).ker = (parameterAction k M t).range :=
  ker_basisSpecialization e ε ht

example [Module.Finite R M] [Module.Free R M] :
    finrank k (M ⧸ (parameterAction k M t).range) = finrank R M :=
  (finiteDimensional_quotient_parameterAction M ε ht).2

example [IsPrincipalIdealRing R] [Module.Finite R M] (hn : t ≠ 0) :
    finrank k (M ⧸ (parameterAction k M t).range) =
      finrank R M + finrank k (parameterAction k M t).ker :=
  (finiteDimensional_parameterAction (M := M) ε hn ht).2.2

end

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf ℂ B)} (b : B)

example (I : Ideal (holomorphicGerms ℂ b)) (h : I ≠ ⊥) :
    ∃ n : ℕ, I = Ideal.span {parameter b ^ n} :=
  exists_ideal_eq_parameter_pow I h

example (hf : N.IsFiniteType) : FiniteDimensional ℂ (moduleParameterKernel N b) :=
  (finiteDimensional_moduleParameterKernel b hf).1

example (hf : N.IsFiniteType) :
    finrank ℂ (moduleFibre N b) =
      finrank (holomorphicGerms ℂ b) (moduleStalk N b) + finrank ℂ (moduleParameterKernel N b) :=
  (finiteDimensional_moduleParameterKernel b hf).2.2

end CurveParameterIndex

section CurvePresentationMinors

open holomorphicGerms TopologicalSpace Filter
open scoped Topology

example {R S I J : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S]
    [Finite I] [Finite J] (v : J → I → R) :
    finrank S (Submodule.span S (range fun j ↦ algebraMap R S ∘ v j)) =
      finrank R (Submodule.span R (range v)) :=
  finrank_span_coordinates v

example {R I J : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Finite I] [Finite J] {n : ℕ} (A : Matrix I J R) :
    n ≤ A.rank ↔ ∃ (r : Fin n → I) (c : Fin n → J), (A.submatrix r c).det ≠ 0 :=
  le_rank_iff_exists_nonzero_minor_of_pid A

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {U : Opens B} {x : B}

example (hx : x ∈ U) (f : HolomorphicFunction ℂ U) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U, ofOpen ℂ hy f = 0 ↔ ofOpen ℂ hx f = 0 :=
  eventually_ofOpen_eq_zero_iff hx f

example {I J : Type} [Finite I] [Finite J]
    (A : Matrix I J (HolomorphicFunction ℂ U)) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U,
      (A.map (ofOpen ℂ hy)).rank = (A.map (ofOpen ℂ hx)).rank :=
  eventually_rank_ofOpen_eq A hx

end CurvePresentationMinors

section CoherentStalkRank

open CategoryTheory holomorphicGerms HolomorphicModule TopologicalSpace Function
open scoped moduleStalk

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf ℂ B)} {U : Opens B}
  {I : Type} [Fintype I] (s : I → onOpen N U)

example (hs : Oka.Stein.Thickening.Generates N s) (x : B) (hx : x ∈ U) :
    Surjective (germCombination s hx) :=
  surjective_germCombination hs hx

example (hc : IsCoherent N) (x : B) (hx : x ∈ U) :
    ∃ (V : Opens B) (e : V ≤ U) (_ : x ∈ V) (J : Type) (_ : Fintype J)
      (A : Matrix I J (HolomorphicFunction ℂ V)), ∀ y : B, ∀ hy : y ∈ V,
        (germCombination s (e hy)).ker =
          Submodule.span (holomorphicGerms ℂ y) (range (A.map (ofOpen ℂ hy)).col) :=
  exists_matrix_of_germ_relations hc s hx

example (hc : IsCoherent N) :
    IsLocallyConstant (fun b : B ↦ finrank (holomorphicGerms ℂ b) (moduleStalk N b)) :=
  isLocallyConstant_finrank_moduleStalk hc

example [PreconnectedSpace B] (hc : IsCoherent N) (b c : B) :
    (finrank ℂ (moduleFibre N b) : ℤ) - finrank ℂ (moduleParameterKernel N b) =
      (finrank ℂ (moduleFibre N c) : ℤ) - finrank ℂ (moduleParameterKernel N c) :=
  finrank_moduleFibre_sub_kernel_eq_of_preconnected hc b c

end CoherentStalkRank

section HigherImageSpecialization

open Function CategoryTheory LineCocycle holomorphicGerms TopologicalSpace
open scoped moduleStalk

section

variable {k A B C D F : Type*} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
  [AddCommGroup D] [Module k D] [AddCommGroup F] [Module k F]
  {i : A →ₗ[k] B} {δ : B →ₗ[k] C} {f : C →ₗ[k] D} {t : F →ₗ[k] D}

example (hi : Exact i δ) (hδ : Exact δ f)
    (e : F ≃ₗ[k] C) (he : f.comp e.toLinearMap = t) :
    ∃ p : B →ₗ[k] t.ker, Exact i p ∧ Surjective p :=
  exists_surjective_exact_to_ker hi hδ e he

end

section

open Oka.Stein.Open Oka.Grauert.Locality OpenImage

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {L M : SheafOfModules.{0} (holomorphicStructureSheaf ℂ B)}
  {U : Opens B} {b : B}

example (hb : b ∈ U) (e : restrict U L ≅ restrict U M) :
    moduleStalk L b ≃ₗ[ℂ] moduleStalk M b :=
  onStalkEquiv hb e

example (g : L ⟶ M) (hb : b ∈ U) (a : HolomorphicFunction ℂ U) (e : restrict U M ≅ restrict U L)
    (h : e.hom ≫ (resF U _).map g = (localScalar a).app (restrict U M)) :
    ∃ σ : moduleStalk M b ≃ₗ[ℂ] moduleStalk L b,
      ∀ v, moduleStalkMap b g (σ v) = ofOpen ℂ hb a • v :=
  exists_stalkEquiv_of_equation g hb a e h

end

variable {E X B : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B) (K : LineCocycle E X ι)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (hd : Dense {x | (fibreDivisorSection hp b).val x ≠ 0})
  [T2Space X] (hpr : IsProperMap p)

local notation "s" => fibreDivisorSection hp b
local notation "R" => higherDirectImage hp K.moduleSheaf

example (q : ℕ) :
    ∃ σ : moduleStalk (R q) b ≃ₗ[ℂ]
        moduleStalk (higherDirectImage hp
          (((CurveDivisor.line (CurveDivisor.point b)).pullback hp).homLine K).moduleSheaf q) b,
      (moduleStalkMap b (higherDirectImageMap hp q (contractSection s K).moduleMap)).comp
        σ.toLinearMap = parameterAction ℂ (moduleStalk (R q) b) (parameter b) :=
  exists_fibreLineStalkEquiv hp b K q

example (q : ℕ) :
    Exact (fibreLineRestriction hp b K q) (fibreLineBoundary hp b K hd q) :=
  exact_fibreLineRestriction_boundary hp b K hd q

example (q : ℕ) : Injective (fibreLineBaseChange hp b K hd q) :=
  injective_fibreLineBaseChange hp b K hd q

example (q : ℕ) :
    ∃ δ : moduleCohomology (divisorModule s K) q →ₗ[ℂ] moduleParameterKernel (R (q+1)) b,
      Exact (fibreLineBaseChange hp b K hd q) δ ∧ Surjective δ :=
  exists_exact_fibreLineBaseChange hp b K hd q

example (q : ℕ) :
    finrank ℂ (moduleCohomology (divisorModule s K) q) =
      finrank (holomorphicGerms ℂ b) (moduleStalk (R q) b) +
        finrank ℂ (moduleParameterKernel (R q) b) +
        finrank ℂ (moduleParameterKernel (R (q+1)) b) :=
  finrank_fibreLineCohomology hp b K hd hpr q

example : finrank ℂ (moduleParameterKernel (R 0) b) = 0 :=
  finrank_moduleParameterKernel_zeroImage hp b K hd

end HigherImageSpecialization

section EulerCharacteristicOnFibres

open CategoryTheory LineCocycle holomorphicGerms TopologicalSpace Filter
open scoped moduleStalk

variable {E X B : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B) (K : LineCocycle E X ι)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (hd : Dense {x | (fibreDivisorSection hp b).val x ≠ 0})
  [T2Space X] (hpr : IsProperMap p)

example (y : B) :
    ∃ (W : Opens B) (n : ℕ), y ∈ W ∧
      ∀ A : SheafOfModules.{0} (holomorphicStructureSheaf E X), IsCoherent A →
      ∀ q : ℕ, n ≤ q → ∀ z ∈ W, Subsingleton (moduleStalk (higherDirectImage hp A q) z) :=
  exists_higherDirectImage_bound hp hpr y

example {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)} (ha : IsCoherent A)
    (hs : ∀ x, p x ≠ b → Subsingleton (moduleStalk A x)) :
    ∀ᶠ q in atTop, Subsingleton (moduleCohomology A q) :=
  eventually_subsingleton_cohomology_of_fibre hp hpr ha hs

example : ∀ᶠ n in atTop, moduleEulerChar (divisorModule (fibreDivisorSection hp b) K) =
    ∑ q ∈ Finset.range n, (-1 : ℤ) ^ q *
      finrank (holomorphicGerms ℂ b) (moduleStalk (higherDirectImage hp K.moduleSheaf q) b) :=
  eventually_fibreLineEuler_eq_sum hp b K hd hpr

example [PreconnectedSpace B] (c : B) (hc : Dense {x | (fibreDivisorSection hp c).val x ≠ 0}) :
    moduleEulerChar (divisorModule (fibreDivisorSection hp b) K) =
      moduleEulerChar (divisorModule (fibreDivisorSection hp c) K) :=
  moduleEulerChar_fibreLine_eq hp b K hd hpr c hc

end EulerCharacteristicOnFibres

section ProductAndChernEuler

open LineCocycle Function

attribute [local instance] productCharts isManifold_product

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  {ι : Type*} (K : LineCocycle (E × ℂ) (X × B) ι)

example (b : B) (x : X) :
    Injective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E × ℂ) (fun y : X ↦ (y,b)) x) :=
  injective_mfderiv_product_incl b x

example (b : B) :
    moduleEulerChar (divisorModule (fibreDivisorSection contMDiff_product_snd b) K) =
      (K.pullback (contMDiff_product_incl b)).holomorphicEulerChar :=
  moduleEulerChar_product_slice K b

example [PreconnectedSpace B] (b c : B) :
    (K.pullback (contMDiff_product_incl b)).holomorphicEulerChar =
      (K.pullback (contMDiff_product_incl c)).holomorphicEulerChar :=
  K.holomorphicEulerChar_product_eq b c

variable {κ : Type*} (L : LineCocycle E X ι) (D : LineCocycle E X κ)

example (u : D.LogAtlas) :
    (u.scaling.pullback (contMDiff_product_incl (1 : ℂ))).Iso D := u.scalingOneIso

example (u : D.LogAtlas) :
    (L.tensor D).holomorphicEulerChar = L.holomorphicEulerChar :=
  holomorphicEulerChar_tensor_logAtlas L u

example (h : L.firstChern = D.firstChern) :
    L.holomorphicEulerChar = D.holomorphicEulerChar :=
  holomorphicEulerChar_eq_of_firstChern_eq h

example (h : L.firstChern = 0) :
    L.holomorphicEulerChar = structureEulerChar E X :=
  holomorphicEulerChar_eq_of_firstChern_eq_zero h

end ProductAndChernEuler

section BettiCyclicCovers

open Function LineCocycle

example (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] (h : 0 < finrank ℤ A) :
    ∃ f : A →+ ℤ, Surjective f := by
  obtain ⟨f,z,hz⟩ := exists_integer_functional_eq_one A h
  exact ⟨f, fun n ↦ ⟨n • z, by rw [map_zsmul, hz, smul_eq_mul, mul_one]⟩⟩

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

example (hb : 0 < firstBettiNumber X) :
    ∃ L : LineCocycle E X X, L.firstChern = 0 ∧
      (L.power 12).IsTrivial ∧ ¬ (L.power 6).IsTrivial ∧ ¬ (L.power 4).IsTrivial := by
  obtain ⟨L,hL,h⟩ := exists_firstChern_eq_zero_orderOf E hb (n := 12) (by decide)
  refine ⟨L,hL,?_⟩
  rw [isTrivial_power_iff,isTrivial_power_iff,isTrivial_power_iff,h]
  decide

example (hb : 0 < firstBettiNumber X) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      CompactSpace Y ∧ T2Space Y ∧ IsCoveringMap p ∧
      (∀ x, Nat.card {y : Y // p y = x} = 3) ∧ IsCyclic (deck p) ∧
      structureEulerChar E Y = 3 * structureEulerChar E X := by
  obtain ⟨Y,t,c,m,k,p,hY,hT,hp,_,_,hd,hu,_,he⟩ :=
    exists_cyclic_cover_euler_of_firstBettiNumber_pos E hb (n := 3) (by decide)
  exact ⟨Y,t,c,m,k,p,hY,hT,hp,hd,hu,by simpa using he⟩

end BettiCyclicCovers

section FrameExpansion

open Function CategoryTheory CategoryTheory.Limits TopologicalSpace LineCocycle

variable {E G ι : Type*} {X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [Group G] {A : G → X → X} {χ : G →* ℂˣ} {π : X → Y}
  {L : LineCocycle E Y ι} (hπ : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ π)
  (v : (L.pullback hπ.contMDiff).sections) (hv : ∀ x, v.val x ≠ 0)
  (hover : ∀ g, π ∘ A g = π) (hχ : ∀ g x, v.val (A g x) = (χ g : ℂ) * v.val x)
variable (hs : Surjective π) (ht : ∀ x y, π x = π y → ∃ g, A g x = y)
variable [Finite G] (ha : ∀ g, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (A g)) (ha₁ : ∀ x, A 1 x = x)
  (ham : ∀ g h x, A (g * h) x = A g (A h x)) (hinj : Injective χ)

example (i : ℤ) (t : (L.power (-i)).sections) (x : X) :
    ((frameWeightDescent hπ v hv hover hχ hs ht i).symm t).val x =
      v.val x ^ i * t.val (π x) :=
  frameWeightDescent_symm_apply hπ v hv hover hχ hs ht t x

example (u : (i : Fin (Nat.card G)) → (L.power (-(i.val : ℤ))).sections) (x : X) :
    ((frameExpansion hπ v hv hover hχ hs ht ha ha₁ ham hinj).symm u).val x =
      ∑ i, v.val x ^ (i.val : ℤ) * (u i).val (π x) :=
  frameExpansion_symm_apply hπ v hv hover hχ hs ht ha ha₁ ham hinj u x

example (U : Opens Y) (u : (i : Fin (Nat.card G)) → (L.power (-(i.val : ℤ))).sectionsOn U)
    (x : openPreimage hπ U) :
    ((frameExpansionOn hπ v hv hover hχ hs ht ha ha₁ ham hinj U).symm u).val x =
      ∑ i, v.val x.val ^ (i.val : ℤ) * (u i).val (openProjection hπ U x) :=
  frameExpansionOn_symm_apply hπ v hv hover hχ hs ht ha ha₁ ham hinj u x

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

example (U : Opens Y) (u : (trivial E X).sectionsOn (openPreimage hπ U))
    (i : Fin (Nat.card G)) :
    ((frameDirectImageIso hπ v hv hover hχ hs ht ha ha₁ ham hinj).hom ≫
      biproduct.π (fun i : Fin (Nat.card G) ↦ (L.power (-(i.val : ℤ))).moduleSheaf) i).val.app
        (Opposite.op U) u = frameExpansionOn hπ v hv hover hχ hs ht ha ha₁ ham hinj U u i :=
  frameDirectImageIso_hom_π_app hπ v hv hover hχ hs ht ha ha₁ ham hinj U u i

end FrameExpansion

section RootCohomology

open LineCocycle

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  [T2Space M] [FiniteDimensional ℂ E] [CompactSpace M]

example (q : ℕ) :
    Nonempty ((trivial E (L.Root s hn hs)).cohomology q ≃ₗ[ℂ]
      ((i : Fin n) → (L.power (-(i.val : ℤ))).cohomology q)) :=
  ⟨Root.cohomologyEquiv q⟩

example (q : ℕ) :
    finrank ℂ ((trivial E (L.Root s hn hs)).cohomology q) =
      ∑ i : Fin n, finrank ℂ ((L.power (-(i.val : ℤ))).cohomology q) :=
  Root.finrank_cohomology q

example :
    structureEulerChar E (L.Root s hn hs) =
      ∑ i : Fin n, (L.power (-(i.val : ℤ))).holomorphicEulerChar :=
  Root.structureEulerChar_eq_sum

example (hL : L.firstChern = 0) :
    structureEulerChar E (L.Root s hn hs) = n * structureEulerChar E M :=
  Root.structureEulerChar_eq_mul hL

example (s₂ : (L.power (2 : ℕ)).sections) (hs₂ : ∀ x, s₂.val x ≠ 0) :
    structureEulerChar E (L.Root s₂ (show 0 < 2 by decide) hs₂) =
      (L.power 0).holomorphicEulerChar + (L.power (-1)).holomorphicEulerChar := by
  rw [Root.structureEulerChar_eq_sum]
  simp [Fin.sum_univ_two]

end RootCohomology

section PeriodRestriction

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

example {I : Type} [Fintype I] (a : I → ℝ) {i : I} (hi : a i ≠ 0) :
    ∃ (f : ℝ →+ ℚ) (m : I → ℤ), m i ≠ 0 ∧ ∀ j, f (a j) = m j :=
  exists_additive_integral_values a hi

example {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {Z : Set X} (hz : IsCompact Z) {b : Hs (GX (TopCat.of X) ℝ) 1}
    (h : BaseMap.pullConstant (Trace.incl (X := TopCat.of X) Z) ℝ 1 b = 0) :
    ∃ U : Opens X, Z ⊆ (U : Set X) ∧
      BaseMap.pullConstant (Trace.incl (X := TopCat.of X) (U : Set X)) ℝ 1 b = 0 :=
  DirectImage.exists_open_pullConstant_eq_zero hz h

example {A : Type} [AddCommGroup A] {f : A →+ ℤ} (hf : f ≠ 0) :
    ∃ (g : A →+ ℤ) (z : A) (d : ℤ), g z = 1 ∧ d ≠ 0 ∧ f = d • g :=
  exists_primitive_integer_multiple hf

example {X : Type} [TopologicalSpace X] {b : SingularCohomology X ℤ 1} (hb : b ≠ 0) :
    ∃ (a : SingularCohomology X ℤ 1) (z : FirstHomology X) (d : ℤ),
      Singular.cohomologyOneEquiv X ℤ a z = 1 ∧ d ≠ 0 ∧ b = d • a :=
  Singular.exists_primitive_multiple hb

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

example {I : Type} [Fintype I] (u : I → Hs (GX (TopCat.of X) ℤ) 1) (a : I → ℝ) :
    constantHolomorphicClass E X Complex.ofRealHom.toAddMonoidHom 1 (realPeriodCombination u a) =
      ∑ i, (a i : ℂ) • integralHolomorphicClass E X 1 (u i) :=
  constantHolomorphicClass_realPeriodCombination u a E _

variable {F : LineCocycle E X X} {s : F.sections}

example (hs : s ≠ 0) (hc : IsPreconnected {x | s.val x = 0})
    (hd : finrank ℂ (moduleCohomology (LineCocycle.divisorStructureModule s) 1) = 1)
    (hb : 3 ≤ firstBettiNumber X) :
    ∃ (b : Hs (GX (TopCat.of X) ℤ) 1) (U : Opens X),
      integralHolomorphicClass E X 1 b ≠ 0 ∧ {x | s.val x = 0} ⊆ (U : Set X) ∧
      holomorphicCohomologyPullback (contMDiff_subtypeVal (U := U)) 1
        (integralHolomorphicClass E X 1 b) = 0 := by
  apply LineCocycle.exists_integralPeriod_zeroOn s hs hc
  rw [hd]
  exact lt_of_lt_of_le (by norm_num) hb

end PeriodRestriction

section CanonicalDivisorObstruction

open CategoryTheory TopologicalSpace LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  {ι : Type} {F : LineCocycle E X ι} {s : F.sections}

example (hs : s ≠ 0) (hc : IsPreconnected {x | s.val x = 0})
    (hd : finrank ℂ (moduleCohomology (divisorStructureModule s) 1) = 1)
    (hb : 3 ≤ firstBettiNumber X) {n : ℕ} (hn : 0 < n) :
    ∃ (U : Opens X) (L : LineCocycle E X X), {x | s.val x = 0} ⊆ (U : Set X) ∧
      L.firstChern = 0 ∧ orderOf L.picardClass = n ∧ (L.restrict U).IsTrivial := by
  apply exists_torsion_trivialOn_divisor s hs hc _ hn
  rw [hd]
  exact lt_of_lt_of_le (by norm_num) hb

example (hs : s ≠ 0) (hc : IsPreconnected {x | s.val x = 0})
    (hd : finrank ℂ (moduleCohomology (divisorStructureModule s) 1) = 1)
    (hb : 3 ≤ firstBettiNumber X) :
    ∃ A : LineCocycle E X X, orderOf A.picardClass = 2 ∧
      Nonempty (divisorStructureModule s ≅ divisorModule s A) ∧
      1 ≤ finrank ℂ (A.cohomology 1) + finrank ℂ ((F.homLine A).cohomology 2) := by
  obtain ⟨A,_,ho,he,h⟩ := exists_torsion_divisor_inequality s hs hc
    (by rw [hd]; exact lt_of_lt_of_le (by norm_num) hb) (n := 2) (by decide)
  rw [hd] at h
  exact ⟨A,ho,he,h⟩

example (ha : algebraicDimension E X = 0) (ht : F.IsTorsion) (hn : ¬ F.IsTrivial)
    {u : (canonicalLine E X).sections} (hu : u ≠ 0) :
    Subsingleton (F.Hom (canonicalLine E X)) :=
  subsingleton_hom_of_torsion ha ht hn hu

example (h : ∀ q, 3 ≤ q → Subsingleton (F.cohomology q)) :
    F.holomorphicEulerChar = (finrank ℂ F.sections : ℤ) - finrank ℂ (F.cohomology 1) +
      finrank ℂ (F.cohomology 2) :=
  F.holomorphicEulerChar_three_terms h

example (h : ∀ q, 3 ≤ q → Subsingleton (holomorphicCohomology E X q)) :
    structureEulerChar E X = 1 - (finrank ℂ (holomorphicCohomology E X 1) : ℤ) +
      finrank ℂ (holomorphicCohomology E X 2) :=
  structureEulerChar_three_terms h

example (ha : algebraicDimension E X = 0) (hb : 3 ≤ firstBettiNumber X)
    (hs : s ≠ 0) (hc : IsPreconnected {x | s.val x = 0})
    (hd : finrank ℂ (moduleCohomology (divisorStructureModule s) 1) = 1)
    (hχ : 0 ≤ structureEulerChar E X) {u : (canonicalLine E X).sections} (hu : u ≠ 0) :
    (∃ (μ : Type) (B : LineCocycle E X μ), Subsingleton (B.Hom (canonicalLine E X)) ∧
      0 < finrank ℂ (B.cohomology 2)) ∨
    ∃ A : LineCocycle E X X, A.firstChern = 0 ∧ orderOf A.picardClass = 2 ∧
      ∃ q, 3 ≤ q ∧ Nontrivial (A.cohomology q) :=
  exists_higher_obstruction ha hb hs hc hd hχ hu

example (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 0)
    (hb : 3 ≤ firstBettiNumber X) (hχ : 0 ≤ structureEulerChar E X)
    (hg : 0 < finrank ℂ (canonicalLine E X).sections) :
    (canonicalLine E X).IsTrivial ∨
    (∃ (μ : Type) (B : LineCocycle E X μ), Subsingleton (B.Hom (canonicalLine E X)) ∧
      0 < finrank ℂ (B.cohomology 2)) ∨
    ∃ A : LineCocycle E X X, A.firstChern = 0 ∧ orderOf A.picardClass = 2 ∧
      ∃ q, 3 ≤ q ∧ Nontrivial (A.cohomology q) :=
  hm.canonical_trivial_or_higher_obstruction ha hb hχ hg

end CanonicalDivisorObstruction

section RealPeriodComparison

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module
open ANNS.ChapterII

example {V : Type} [AddCommGroup V] [Module ℝ V] (S : Submodule ℝ V)
    [FiniteDimensional ℝ (V ⧸ S)] :
    finrank ℝ (V ⧸ S) ≤ 1 ↔
    ∀ x y : V, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y ∈ S :=
  ⟨exists_mem_combination_of_finrank_quotient_le_one S,finrank_quotient_le_one_of_mem_combination S⟩

example (G : Type) [AddCommGroup G] [Module.Finite ℤ G] :
    ∃ z : Fin (finrank ℤ G) → (G →+ ℤ), ∀ f : G →+ ℝ,
      ∃ c : Fin (finrank ℤ G) → (ℤ →ₗ[ℤ] ℝ), ∀ x, f x = ∑ i, c i (z i x) :=
  exists_integral_character_system G ℝ

example (X : Type) [TopologicalSpace X] [Module.Finite ℤ (IntegralHomology X 1)] :
    ∃ u : Fin (finrank ℤ (IntegralHomology X 1)) → SingularCohomology X ℤ 1,
      ∀ v : SingularCohomology X ℝ 1,
      ∃ c : Fin (finrank ℤ (IntegralHomology X 1)) → (ℤ →ₗ[ℤ] ℝ),
        v = ∑ i, ANNS.Integral.SimplicialCochains.ordinaryCoefficientMap
          (simplices X) (c i) 1 (u i) :=
  Singular.exists_integral_spanning_classes X ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

example (q : ℕ) (x : Hs (GX (TopCat.of X) ℤ) q) :
    integralHolomorphicClass E X q x ∈ realPeriodImage E X q :=
  integralHolomorphicClass_mem_realPeriodImage E X q x

example [T2Space X] [ParacompactSpace X] (y : holomorphicCohomology E X 1) :
    y ∈ realPeriodImage E X 1 ↔
      ∃ v, singularToHolomorphic E X Complex.ofRealHom.toAddMonoidHom 1 v = y :=
  mem_realPeriodImage_iff_singular E X y

variable [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]

example :
    (finrank ℝ (realPeriodImage E X 1) : ℕ∞) = firstBettiNumber X :=
  finrank_realPeriodImage_one E X

example (hb : firstBettiNumber X = 3) (hq : finrank ℂ (holomorphicCohomology E X 1) = 2) :
    finrank ℝ (holomorphicCohomology E X 1 ⧸ realPeriodImage E X 1) = 1 := by
  have h := firstBettiNumber_add_realPeriodCodimension E X
  rw [hb,hq] at h
  have h' : 3 + finrank ℝ (holomorphicCohomology E X 1 ⧸ realPeriodImage E X 1) = 2 * 2 := by exact_mod_cast h
  omega

end RealPeriodComparison

section ImaginaryCechCriterion

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module
open ANNS.ChapterII

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U : X → Opens X}

example (hu : iSup U = ⊤)
    {z : A (holomorphicAdditiveSheaf E X) U 1} (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0)
    (hr : ∀ (W : Opens X) (i j : X) (hi : W ≤ U i) (hj : W ≤ U j) (v : W),
      (holomorphicEdge z i j hi hj v).im = 0) :
    holomorphicCechClass hu hz ∈ realPeriodImage E X 1 :=
  mem_realPeriodImage_of_im_eq_zero hu hz hr

example (hu : iSup U = ⊤)
    {z : A (holomorphicAdditiveSheaf E X) U 1} (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0)
    (g : ∀ i, HolomorphicFunction E (U i))
    (h : ∀ (W : Opens X) (i j : X) (hi : W ≤ U i) (hj : W ≤ U j) (v : W),
      (holomorphicEdge z i j hi hj v).im =
        (g j ⟨v.val,hj v.property⟩ - g i ⟨v.val,hi v.property⟩).im) :
    holomorphicCechClass hu hz ∈ realPeriodImage E X 1 :=
  mem_realPeriodImage_of_imaginary_coboundary hu hz g h

example (hu : iSup U = ⊤)
    {z : A (holomorphicAdditiveSheaf E X) U 1} (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0) {V : X → Opens X} (hv : iSup V = ⊤)
    (r : Refinement (X := TopCat.of X) U V) :
    holomorphicCechClass hv (pull_holomorphicCochain_closed r hz) =
      holomorphicCechClass hu hz :=
  holomorphicCechClass_pull r hu hv hz

example (hu : iSup U = ⊤) {z w : A (holomorphicAdditiveSheaf E X) U 1}
    (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0)
    (hw : d (holomorphicAdditiveSheaf E X) U 1 w = 0) :
    holomorphicCechClass hu (scaleHolomorphicCochain_add_closed 1 (-1) hz hw) =
      holomorphicCechClass hu hz - holomorphicCechClass hu hw := by
  rw [holomorphicCechClass_combination hu 1 (-1) hz hw]
  simp [sub_eq_add_neg]

example (hu : iSup U = ⊤) {z w : A (holomorphicAdditiveSheaf E X) U 1}
    (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0)
    (hw : d (holomorphicAdditiveSheaf E X) U 1 w = 0) :
    HasImaginaryPrimitiveCombination z w ↔
      ∃ (a b : ℝ), (a ≠ 0 ∨ b ≠ 0) ∧
        a • holomorphicCechClass hu hz + b • holomorphicCechClass hu hw ∈ realPeriodImage E X 1 :=
  hasImaginaryPrimitiveCombination_iff hu hz hw

example (hu : iSup U = ⊤)
    {z : A (holomorphicAdditiveSheaf E X) U 1} (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0) :
    HasImaginaryPrimitiveCombination z z := by
  apply (hasImaginaryPrimitiveCombination_iff hu hz hz).mpr
  exact ⟨1,-1,Or.inl one_ne_zero,by simp⟩

example (h : ∀ U : X → Opens X, iSup U = ⊤ →
      ∀ z w : A (holomorphicAdditiveSheaf E X) U 1,
        d (holomorphicAdditiveSheaf E X) U 1 z = 0 →
        d (holomorphicAdditiveSheaf E X) U 1 w = 0 → HasImaginaryPrimitiveCombination z w) :
    finrank ℝ (holomorphicCohomology E X 1 ⧸ realPeriodImage E X 1) ≤ 1 :=
  realPeriodCodimension_le_one_of_imaginary_primitives h

variable [FiniteDimensional ℂ E] [CompactSpace X] [T2Space X] [PreconnectedSpace X]

example :
    ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤ firstBettiNumber X + 1 ↔
    ∀ U : X → Opens X, iSup U = ⊤ →
      ∀ z w : A (holomorphicAdditiveSheaf E X) U 1,
        d (holomorphicAdditiveSheaf E X) U 1 z = 0 →
        d (holomorphicAdditiveSheaf E X) U 1 w = 0 → HasImaginaryPrimitiveCombination z w :=
  twice_irregularity_le_iff_imaginary_primitives E X

example (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (h : ∀ U : X → Opens X, iSup U = ⊤ →
      ∀ z w : A (holomorphicAdditiveSheaf E X) U 1,
        d (holomorphicAdditiveSheaf E X) U 1 z = 0 →
        d (holomorphicAdditiveSheaf E X) U 1 w = 0 → HasImaginaryPrimitiveCombination z w) : 3 ≤ firstBettiNumber X := by
  have hh := twice_irregularity_le_of_imaginary_primitives h
  rw [hq] at hh
  by_contra! ht
  have hu : firstBettiNumber X + 1 ≤ 3 := Order.add_one_le_of_lt ht
  exact (by norm_num : ¬ (((2 * 2 : ℕ) : ℕ∞) ≤ 3)) (hh.trans hu)

end ImaginaryCechCriterion

section BettiPeriodBounds

open Function

example {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (v : Fin 5 → V) (hv : finrank ℂ V ≤ 3) :
    ∃ w : Fin 2 → Fin 5 → ℂ, LinearIndependent ℂ w ∧ ∀ j, (∑ i, w j i • v i) = 0 :=
  exists_independent_relations v (by simp; omega)

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

example :
    firstBettiNumber X ≤ ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) :=
  firstBetti_le_twice_irregularity E X

example (hb : 0 < firstBettiNumber X) :
    0 < finrank ℂ (holomorphicCohomology E X 1) :=
  irregularity_pos_of_firstBettiNumber_pos E hb

example (hq : finrank ℂ (holomorphicCohomology E X 1) = 2) (hb : 3 ≤ firstBettiNumber X) :
    ∃ α : holomorphicOneForms E X, α ≠ 0 := by
  obtain ⟨v,hv⟩ := exists_independent_oneForms_of_firstBettiNumber_ge
    (E := E) (X := X) (n := 1) (by rw [hq]; norm_num; exact hb)
  exact ⟨v 0,hv.ne_zero 0⟩

example (hq : finrank ℂ (holomorphicCohomology E X 1) = 3) (hb : 5 ≤ firstBettiNumber X) :
    ∃ α : Fin 2 → holomorphicOneForms E X, LinearIndependent ℂ α :=
  exists_independent_oneForms_of_firstBettiNumber_ge (by rw [hq]; norm_num; exact hb)

example (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0) :
    firstBettiNumber X ≤ ((finrank ℂ (holomorphicCohomology E X 1) + 2 : ℕ) : ℕ∞) := by
  let : FiniteDimensional ℂ (holomorphicOneForms E X) :=
    finiteDimensional_holomorphicOneForms_of_algebraicDimension_zero ha d
  apply (firstBettiNumber_le_irregularity_add_oneForms E X).trans
  exact_mod_cast Nat.add_le_add_left (finrank_holomorphicOneForms_le_two ha d) _

example (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (hb : ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤
      firstBettiNumber X + 1) :
    finrank ℂ (holomorphicCohomology E X 1) ≤ 3 := by
  let : FiniteDimensional ℂ (holomorphicOneForms E X) :=
    finiteDimensional_holomorphicOneForms_of_algebraicDimension_zero ha d
  have h := finrank_holomorphicOneForms_le_two ha d
  have h' := irregularity_le_oneForms_add_one hb
  omega

example (hb : ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤
      firstBettiNumber X + 1) :
    finrank ℂ (holomorphicCohomology E X 1) = 0 ↔ firstBettiNumber X = 0 :=
  irregularity_zero_iff_of_betti_bound hb

example (hb : ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤
      firstBettiNumber X + 1)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2) :
    firstBettiNumber X = 3 ∨ firstBettiNumber X = 4 :=
  firstBettiNumber_three_or_four_of_irregularity_two hb hq

end BettiPeriodBounds

section TripleEulerTest

open Function

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

example (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (hb : 0 < firstBettiNumber X) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      IsCompactComplexSurface E Y ∧ IsCoveringMap p ∧ IsCyclic (deck p) ∧
      (∀ x, Nat.card {y : Y // p y = x} = 3) ∧ algebraicDimension E Y = 0 ∧
      structureEulerChar E Y = 3 * structureEulerChar E X := by
  obtain ⟨Y,t,c,m,k,p,hY,hp,_,_,hn,hc,haY,_,_,he⟩ :=
    exists_euler_cover_of_algebraicDimension_zero d ha hb (n := 3) (by decide)
  exact ⟨Y,t,c,m,k,p,hY,hp,hc,hn,haY,by simpa using he⟩

example (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (hv : ∀ i, 3 ≤ i → Subsingleton (holomorphicCohomology E X i))
    (ht : finrank ℂ (holomorphicCohomology E X 2) ≤ finrank ℂ (canonicalLine E X).sections)
    (hr : finrank ℂ (holomorphicCohomology E X 1) ≤ finrank ℂ (holomorphicOneForms E X) + 1) :
    -2 ≤ structureEulerChar E X ∧ structureEulerChar E X ≤ 2 :=
  structureEulerChar_bounds_of_algebraicDimension_zero d ha hv ht hr

example (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (he : 3 ≤ |structureEulerChar E X|) :
    (∃ i, 3 ≤ i ∧ Nontrivial (holomorphicCohomology E X i)) ∨
    finrank ℂ (canonicalLine E X).sections < finrank ℂ (holomorphicCohomology E X 2) ∨
    finrank ℂ (holomorphicOneForms E X) + 1 < finrank ℂ (holomorphicCohomology E X 1) :=
  cohomology_obstruction_of_large_structureEulerChar d ha he

example (ha : algebraicDimension E X = 0) (he : structureEulerChar E X = 0)
    (hv : ∀ i, 3 ≤ i → Subsingleton (holomorphicCohomology E X i))
    (ht : finrank ℂ (holomorphicCohomology E X 2) = finrank ℂ (canonicalLine E X).sections)
    (hb : ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤
      firstBettiNumber X + 1) :
    (firstBettiNumber X = 1 ∧ finrank ℂ (holomorphicCohomology E X 1) = 1 ∧
      finrank ℂ (canonicalLine E X).sections = 0) ∨
    ((firstBettiNumber X = 3 ∨ firstBettiNumber X = 4) ∧
      finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ finrank ℂ (canonicalLine E X).sections = 1) :=
  betti_cases_of_structureEulerChar_eq_zero ha he hv ht hb

example (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (hv : ∀ i, 3 ≤ i → Subsingleton (holomorphicCohomology E X i))
    (ht : finrank ℂ (holomorphicCohomology E X 2) = finrank ℂ (canonicalLine E X).sections)
    (hb : ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤
      firstBettiNumber X + 1) :
    (firstBettiNumber X = 0 ∧ finrank ℂ (holomorphicCohomology E X 1) = 0 ∧
      finrank ℂ (canonicalLine E X).sections ≤ 1 ∧
      structureEulerChar E X = 1 + (finrank ℂ (canonicalLine E X).sections : ℤ)) ∨
    (structureEulerChar E X = 0 ∧
      (firstBettiNumber X = 1 ∧ finrank ℂ (holomorphicCohomology E X 1) = 1 ∧
        finrank ℂ (canonicalLine E X).sections = 0 ∨
       (firstBettiNumber X = 3 ∨ firstBettiNumber X = 4) ∧
        finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ finrank ℂ (canonicalLine E X).sections = 1)) ∨
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      IsCompactComplexSurface E Y ∧ IsCoveringMap p ∧ Surjective p ∧
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧
      (∀ x, Nat.card {y : Y // p y = x} = 3) ∧ IsCyclic (deck p) ∧
      algebraicDimension E Y = 0 ∧ firstBettiNumber X ≤ firstBettiNumber Y ∧
      finrank ℂ (holomorphicCohomology E X 1) ≤ finrank ℂ (holomorphicCohomology E Y 1) ∧
      structureEulerChar E Y = 3 * structureEulerChar E X ∧
      ((∃ i, 3 ≤ i ∧ Nontrivial (holomorphicCohomology E Y i)) ∨
       finrank ℂ (canonicalLine E Y).sections < finrank ℂ (holomorphicCohomology E Y 2) ∨
       firstBettiNumber Y + 1 < ((2 * finrank ℂ (holomorphicCohomology E Y 1) : ℕ) : ℕ∞)) :=
  betti_cases_or_triple_cover_obstruction d ha hv ht hb

end TripleEulerTest

section AlternatingPeriodComparison

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module
open ANNS.ChapterII Singular HolomorphicModule Function
open scoped ComplexConjugate

example (x y : ℂ) :
    (squareDifference x y).im = ‖y‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 :=
  squareDifference_im x y

example :
    (squareDifference 0 1 + squareDifference 1 (1 + Complex.I) -
      squareDifference 0 (1 + Complex.I)).re = 1 := by
  rw [squareDifference_triple]
  simp

example :
    (squareDifference 0 Complex.I + squareDifference Complex.I (1 + Complex.I) -
      squareDifference 0 (1 + Complex.I)).re = -1 := by
  rw [squareDifference_triple]
  simp

example {V : Type} [AddCommGroup V] [Module ℂ V]
    {v : Fin 3 → V} (hv : LinearIndependent ℝ v)
    {u : Fin 3 → ℂ} (hn : u ≠ 0) (hu : (∑ i, u i • v i) = 0) :
    ∃ i j, (u j * conj (u i)).im ≠ 0 :=
  exists_nonzero_area_of_relation hv hn hu

example (φ : (Fin 3 → ℤ) →+ ℂ)
    {i j : Fin 3} (hij : (φ (Pi.single j 1) * conj (φ (Pi.single i 1))).im ≠ 0)
    {a : ℝ} (ha : a ≠ 0) :
    ∃ (l : ℝ →+ ℚ) (x y : (Fin 3 → ℤ) →+ ℚ),
      x (Pi.single i 1) = 0 ∧ y (Pi.single i 1) ≠ 0 ∧
      x (Pi.single j 1) ≠ 0 ∧ y (Pi.single j 1) = 0 ∧
      ∀ v w, x v * y w - x w * y v = l (a * (φ w * conj (φ v)).im) :=
  exists_rational_period_area φ hij ha

example {Y : TopCat.{0}} {ι : Type} {U : ι → Opens Y}
    {x y c : A (GX Y ℚ) U 1} (hx : d (GX Y ℚ) U 1 x = 0) (hy : d (GX Y ℚ) U 1 y = 0)
    (h : ∀ (i j k : ι) (p : Y), p ∈ U i → p ∈ U j → p ∈ U k →
      Transition.value c i j p + Transition.value c j k p - Transition.value c i k p =
        Transition.value x i j p * Transition.value y j k p -
          Transition.value x j k p * Transition.value y i j p) :
    ∃ u, IsTwistedLift x y u :=
  exists_twistedLift_of_alternating_difference hx hy h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X] [ConnectedSpace X]

example (hb : firstBettiNumber X = 3) (hq : finrank ℂ (holomorphicCohomology E X 1) = 2) :
    ∃ (U : X → Opens X) (_ : ∀ i, i ∈ U i) (hu : iSup U = ⊤)
      (w : A (holomorphicAdditiveSheaf E X) U 1) (hw : d (holomorphicAdditiveSheaf E X) U 1 w = 0),
      holomorphicCechClass hu hw ∉ realPeriodImage E X 1 :=
  exists_nonreal_holomorphicCechClass_of_three hb hq

example {U : X → Opens X} (hu : iSup U = ⊤)
    {w : A (holomorphicAdditiveSheaf E X) U 1} (hw : d (holomorphicAdditiveSheaf E X) U 1 w = 0)
    (hn : holomorphicCechClass hu hw ∉ realPeriodImage E X 1)
    (b : ℝ) (V : X → Opens X) (hv : iSup V = ⊤)
    (r : X → X) (hr : ∀ i, V i ≤ U (r i)) (g : ∀ i, HolomorphicFunction E (V i))
    (hg : ∀ (W : Opens X) (i j : X) (hi : W ≤ V i) (hj : W ≤ V j) (v : W),
      ((b : ℂ) * holomorphicEdge w (r i) (r j) (hi.trans (hr i)) (hj.trans (hr j)) v).im =
        (g j ⟨v.val,hj v.property⟩ - g i ⟨v.val,hi v.property⟩).im) : b = 0 :=
  eq_zero_of_imaginary_primitive_of_nonreal hu hw hn b V hv r hr g hg

example (hb : firstBettiNumber X = 3) (hq : finrank ℂ (holomorphicCohomology E X 1) = 2) :
    ∃ (u : Fin 3 → Hs (GX (TopCat.of X) ℤ) 1) (φ : (Fin 3 → ℤ) →+ ℂ),
      LinearIndependent ℝ (fun i ↦ integralHolomorphicClass E X 1 (u i)) ∧
      constantHolomorphicClass E X φ 1 (integralTupleClass u) = 0 ∧
      ∃ i j, (φ (Pi.single j 1) * conj (φ (Pi.single i 1))).im ≠ 0 :=
  exists_three_periods_nonzero_area hb.ge (by omega)

example (h : HasSquareImaginaryComparison E X) (hb : firstBettiNumber X = 3) (hq : finrank ℂ (holomorphicCohomology E X 1) = 2) :
    ∃ (U : X → Opens X) (hu : iSup U = ⊤) (x y : A (GX (TopCat.of X) ℚ) U 1)
      (hx : d (GX (TopCat.of X) ℚ) U 1 x = 0) (hy : d (GX (TopCat.of X) ℚ) U 1 y = 0),
      LinearIndependent ℝ ![rationalCechClass E hu x hx,rationalCechClass E hu y hy] ∧
      ∃ c, IsTwistedLift x y c :=
  h.exists_independent_lift hb hq

example (ha : algebraicDimension E X = 0) {U : X → Opens X}
    (hu : iSup U = ⊤) {x y : A (GX (TopCat.of X) ℚ) U 1}
    (hx : d (GX (TopCat.of X) ℚ) U 1 x = 0) (hy : d (GX (TopCat.of X) ℚ) U 1 y = 0)
    (h : LinearIndependent ℝ ![rationalCechClass E hu x hx,rationalCechClass E hu y hy]) :
    LinearIndependent ℂ ![rationalCechClass E hu x hx,rationalCechClass E hu y hy] :=
  linearIndependent_complex_rationalCechClass ha hu hx hy h

example (ha : algebraicDimension E X = 0)
    (hb : firstBettiNumber X = 3) (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (h : HasSquareImaginaryComparison E X) :
    ∃ T : RationalExtension X X, rationalCechClass E T.cover T.cocycle T.closed ≠ 0 ∧
      Surjective (moduleCohomologyMap 1 (T.projection E)) :=
  exists_extension_of_square_comparison ha hb hq h

example (ha : algebraicDimension E X = 0)
    (hb : firstBettiNumber X = 3) (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (h : HasSquareImaginaryComparison E X)
    (hz : Subsingleton (holomorphicCohomology E X 3)) :
    ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
      (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)),
      (∀ p : X, ∃ (V : Opens X) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
      (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
      finrank ℂ (moduleCohomology N 2) = 2 * finrank ℂ (holomorphicCohomology E X 2) :=
  exists_rank_two_of_square_comparison ha hb hq h hz

example (ha : algebraicDimension E X = 0)
    (hb : firstBettiNumber X = 3) (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (h : HasSquareImaginaryComparison E X)
    (hz : Subsingleton (holomorphicCohomology E X 3))
    (hp : finrank ℂ (holomorphicCohomology E X 2) = 1) :
    ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
      (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)),
      (∀ p : X, ∃ (V : Opens X) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
      (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
      finrank ℂ (moduleCohomology N 2) = 2 := by
  simpa only [hp,mul_one] using exists_rank_two_of_square_comparison ha hb hq h hz

end AlternatingPeriodComparison

section SurfaceComparisonCases

open Function CategoryTheory TopologicalSpace LineCocycle HolomorphicModule

example {X Y Z : Type} {p : Y → X} {q : Z → Y} {x : X}
    (hp : Nat.card {y // p y = x} = 2)
    (hq : ∀ y, p y = x → Nat.card {z // q z = y} = 3) :
    Nat.card {z // (p ∘ q) z = x} = 6 :=
  card_fibre_comp_of_positive (by decide : 0 < 2) (by decide : 0 < 3) hp hq

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
  (hm : IsMinimalSurface E X)

example {ι : Type} {L : LineCocycle E X ι} (s : (L.power (5 : ℕ)).sections)
    (hs : ∀ x, s.val x ≠ 0) (q : ℕ) :
    ∃ j : (L.power (-8)).cohomology q →ₗ[ℂ]
        holomorphicCohomology E (L.Root s (by decide : 0 < 5) hs) q, Injective j := by
  obtain ⟨j,p,h⟩ := Root.exists_cohomology_retraction s (by decide : 0 < 5) hs (-8) q
  exact ⟨j,h.injective⟩

example {L : LineCocycle E X X} (hL : L.firstChern = 0) (ho : orderOf L.picardClass = 2)
    (h : Nontrivial (L.cohomology 3)) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      IsCompactComplexSurface E Y ∧ IsCoveringMap p ∧ Surjective p ∧
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧
      (∀ x, Nat.card {y : Y // p y = x} = 2) ∧ IsCyclic (deck p) ∧
      algebraicDimension E Y = 0 ∧ firstBettiNumber X ≤ firstBettiNumber Y ∧
      structureEulerChar E Y = 2 * structureEulerChar E X ∧
      ∃ q, 3 ≤ q ∧ Nontrivial (holomorphicCohomology E Y q) :=
  exists_double_cover_of_high_cohomology d ha hL ho (by decide : 3 ≤ 3) h

example (ho : canonicalOrder E X = 1) (he : structureEulerChar E X = 0)
    (hn : ¬ IsComplexTorus E X)
    (hv : ∀ i, 3 ≤ i → Subsingleton (holomorphicCohomology E X i))
    (h₂ : finrank ℂ (holomorphicCohomology E X 2) = 1)
    (hb : ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤ firstBettiNumber X + 1)
    (hs : HasSquareImaginaryComparison E X) :
    firstBettiNumber X = 3 ∧
    ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
      (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)),
      (∀ p : X, ∃ (V : Opens X) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
      (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
      finrank ℂ (moduleCohomology N 2) = 2 := by
  rcases rank_two_obstruction_of_trivial_canonical d ha ho he hn with
    ⟨i,hi,h⟩|h|h|⟨h,_,hr⟩
  · exact (not_nontrivial_iff_subsingleton.mpr (hv i hi) h).elim
  · exact (h h₂).elim
  · exact (not_lt_of_ge hb h).elim
  · exact ⟨h,hr.resolve_left (not_not.mpr hs)⟩

example (ht : 0 < canonicalOrder E X) (hb : 0 < firstBettiNumber X)
    (hn : ¬ IsComplexTorus E X) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      IsCompactComplexSurface E Y ∧ IsMinimalSurface E Y ∧
      IsCoveringMap p ∧ Surjective p ∧ IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧
      ((∀ x, Nat.card {y : Y // p y = x} = canonicalOrder E X) ∨
       (∀ x, Nat.card {y : Y // p y = x} = canonicalOrder E X * 3)) ∧
      algebraicDimension E Y = 0 ∧ canonicalOrder E Y = 1 ∧
      firstBettiNumber X ≤ firstBettiNumber Y ∧
      ((∃ i, 3 ≤ i ∧ Nontrivial (holomorphicCohomology E Y i)) ∨
       finrank ℂ (holomorphicCohomology E Y 2) ≠ 1 ∨
       firstBettiNumber Y + 1 < ((2 * finrank ℂ (holomorphicCohomology E Y 1) : ℕ) : ℕ∞) ∨
       (firstBettiNumber Y = 3 ∧ finrank ℂ (holomorphicCohomology E Y 1) = 2 ∧
         (¬ HasSquareImaginaryComparison E Y ∨
          ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E Y))
           (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E Y)),
           (∀ p : Y, ∃ (V : Opens Y) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
           (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E Y), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
           finrank ℂ (moduleCohomology N 2) = 2))) :=
  exists_cover_of_torsion_not_torus d ha hb ht hn

example (hk : kodairaDimension E X ≠ ⊥)
    (hg : finrank ℂ (canonicalLine E X).sections + finrank ℂ (holomorphicCohomology E X 1) ≤ 1)
    (ht : ¬ (canonicalLine E X).IsTorsion) :
    finrank ℂ (holomorphicCohomology E X 1) < finrank ℂ ((canonicalLine E X).cohomology 1) ∨
    finrank ℂ ((canonicalLine E X).cohomology 2) = 0 ∨
    (∃ (ι : Type) (F : LineCocycle E X ι) (s : F.sections) (D : IsCompactDivisor s),
      D.IsNumericallyConnected hm.dimension ∧ F.intersectionNumber hm.dimension F = 0 ∧
      0 < finrank ℂ (((canonicalLine E X).tensor F).cohomology 2) ∧
      Subsingleton (((canonicalLine E X).tensor F).Hom (canonicalLine E X))) :=
  (hm.torsion_or_adjoint_obstruction ha hk hg).resolve_left ht

example (hq : finrank ℂ (holomorphicCohomology E X 1) = 0)
    (hg : finrank ℂ (canonicalLine E X).sections = 1)
    (hn : ¬ IsK3Surface E X) :
    finrank ℂ (holomorphicCohomology E X 1) < finrank ℂ ((canonicalLine E X).cohomology 1) ∨
    finrank ℂ ((canonicalLine E X).cohomology 2) = 0 ∨
    (∃ (ι : Type) (F : LineCocycle E X ι) (s : F.sections) (D : IsCompactDivisor s),
      D.IsNumericallyConnected hm.dimension ∧ F.intersectionNumber hm.dimension F = 0 ∧
      0 < finrank ℂ (((canonicalLine E X).tensor F).cohomology 2) ∧
      Subsingleton (((canonicalLine E X).tensor F).Hom (canonicalLine E X))) :=
  (hm.k3_or_adjoint_obstruction ha hq hg).resolve_left hn

example (hb : firstBettiNumber X = 1)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 1)
    (hg : finrank ℂ (canonicalLine E X).sections = 0)
    (h : canonicalOrder E X = 0) :
    IsClassVII E X ∨
    finrank ℂ (holomorphicCohomology E X 1) < finrank ℂ ((canonicalLine E X).cohomology 1) ∨
    finrank ℂ ((canonicalLine E X).cohomology 2) = 0 ∨
    (∃ (ι : Type) (F : LineCocycle E X ι) (s : F.sections) (D : IsCompactDivisor s),
      D.IsNumericallyConnected hm.dimension ∧ F.intersectionNumber hm.dimension F = 0 ∧
      0 < finrank ℂ (((canonicalLine E X).tensor F).cohomology 2) ∧
      Subsingleton (((canonicalLine E X).tensor F).Hom (canonicalLine E X))) := by
  rcases hm.classVII_or_cover_obstruction ha hb hq hg with h|⟨ho,_⟩|h
  · exact .inl h
  · omega
  · exact .inr h

example (hb : 3 ≤ firstBettiNumber X) (hχ : 0 ≤ structureEulerChar E X)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (hg : 0 < finrank ℂ (canonicalLine E X).sections)
    (hv : ∀ i, 3 ≤ i → Subsingleton (holomorphicCohomology E X i)) :
    IsComplexTorus E X ∨
    (∃ (μ : Type) (B : LineCocycle E X μ), Subsingleton (B.Hom (canonicalLine E X)) ∧
      0 < finrank ℂ (B.cohomology 2)) ∨
    (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      IsCompactComplexSurface E Y ∧ IsCoveringMap p ∧ Surjective p ∧
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧
      (∀ x, Nat.card {y : Y // p y = x} = 2) ∧ IsCyclic (deck p) ∧
      algebraicDimension E Y = 0 ∧ firstBettiNumber X ≤ firstBettiNumber Y ∧
      structureEulerChar E Y = 2 * structureEulerChar E X ∧
      ∃ q, 3 ≤ q ∧ Nontrivial (holomorphicCohomology E Y q)) ∨
    (canonicalOrder E X = 1 ∧ firstBettiNumber X = 3 ∧
     (¬ HasSquareImaginaryComparison E X ∨
      ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
        (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)),
        (∀ p : X, ∃ (V : Opens X) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
        (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
        2 ≤ finrank ℂ (moduleCohomology N 2))) :=
  hm.torus_or_comparison_obstruction ha hb hχ hq hg hv

example :
    (IsClassVII E X ∨ IsK3Surface E X ∨ IsComplexTorus E X) ∨
    (firstBettiNumber X = 0 ∧ finrank ℂ (holomorphicCohomology E X 1) = 0 ∧
      finrank ℂ (canonicalLine E X).sections = 0 ∧ finrank ℂ (holomorphicCohomology E X 2) = 0 ∧
      finrank ℂ ((canonicalLine E X).cohomology 1) = 0 ∧ structureEulerChar E X = 1 ∧
      ∀ i, 3 ≤ i → Subsingleton (holomorphicCohomology E X i)) ∨
    finrank ℂ (holomorphicCohomology E X 1) < finrank ℂ ((canonicalLine E X).cohomology 1) ∨
    finrank ℂ ((canonicalLine E X).cohomology 2) = 0 ∨
    (∃ (μ : Type) (B : LineCocycle E X μ), Subsingleton (B.Hom (canonicalLine E X)) ∧
      0 < finrank ℂ (B.cohomology 2)) ∨
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X) (n : ℕ),
      IsCompactComplexSurface E Y ∧ IsCoveringMap p ∧ Surjective p ∧
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧ (∀ x, Nat.card {y : Y // p y = x} = n) ∧
      (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = canonicalOrder E X ∨ n = canonicalOrder E X * 3) ∧
      algebraicDimension E Y = 0 ∧ firstBettiNumber X ≤ firstBettiNumber Y ∧
      ((∃ i, 3 ≤ i ∧ Nontrivial (holomorphicCohomology E Y i)) ∨
       finrank ℂ (holomorphicCohomology E Y 2) ≠ finrank ℂ (canonicalLine E Y).sections ∨
       firstBettiNumber Y + 1 < ((2 * finrank ℂ (holomorphicCohomology E Y 1) : ℕ) : ℕ∞) ∨
       (canonicalOrder E Y = 1 ∧ firstBettiNumber Y = 3 ∧
        finrank ℂ (holomorphicCohomology E Y 1) = 2 ∧
        (¬ HasSquareImaginaryComparison E Y ∨
         ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E Y))
           (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E Y)),
           (∀ p : Y, ∃ (V : Opens Y) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
           (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E Y), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
           2 ≤ finrank ℂ (moduleCohomology N 2)))) :=
  hm.algebraicDimension_zero_alternatives ha

end SurfaceComparisonCases

section BlowdownComparison

open CategoryTheory TopologicalSpace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X Y : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  {n : ℕ} {p : X → Y} {ι : Type*}

example (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Y) (L : LineCocycle E Y ι) :
    IsIso (L.pullbackUnit φ.contMDiff) :=
  L.isIso_pullbackUnit_of_equiv φ

example (h : IsBlowdownSequence E n p) (L : LineCocycle E Y ι) :
    ∃ e : ∀ q : ℕ, L.cohomology q ≃ₗ[ℂ] (L.pullback h.holomorphic).cohomology q,
      ∀ x : L.cohomology 0,
        (L.pullback h.holomorphic).cohomologyZero (e 0 x) = L.pullbackSections h.holomorphic (L.cohomologyZero x) :=
  h.exists_cohomologyEquiv L

example (h : IsBlowdownSequence E n p) (L : LineCocycle E Y ι) :
    (L.pullback h.holomorphic).holomorphicEulerChar = L.holomorphicEulerChar :=
  h.holomorphicEulerChar_eq L

example (M : MinimalModel E X) :
    finrank ℂ (holomorphicCohomology E X 1) = finrank ℂ (holomorphicCohomology E M.Space 1) :=
  M.finrank_holomorphicCohomology_eq 1

example (M : MinimalModel E X) : structureEulerChar E X = structureEulerChar E M.Space :=
  M.structureEulerChar_eq

end BlowdownComparison

section ComparisonOnModels

open Function CategoryTheory TopologicalSpace HolomorphicModule

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]

example (M : MinimalModel E X) (ha : algebraicDimension E X = 0) :
    ((IsClassVII E M.Space ∧ kodairaDimension E X = ⊥ ∧ firstBettiNumber X = 1) ∨
      (kodairaDimension E X = 0 ∧ canonicalOrder E M.Space = 1 ∧
        ((IsK3Surface E M.Space ∧ firstBettiNumber X = 0) ∨
         (IsComplexTorus E M.Space ∧ firstBettiNumber X = 4)))) ∨
    (firstBettiNumber X = 0 ∧ finrank ℂ (holomorphicCohomology E X 1) = 0 ∧
      plurigenus E X 1 = 0 ∧ finrank ℂ (holomorphicCohomology E X 2) = 0 ∧
      finrank ℂ ((canonicalLine E M.Space).cohomology 1) = 0 ∧ structureEulerChar E X = 1 ∧
      ∀ i, 3 ≤ i → Subsingleton (holomorphicCohomology E M.Space i)) ∨
    finrank ℂ (holomorphicCohomology E X 1) < finrank ℂ ((canonicalLine E M.Space).cohomology 1) ∨
    finrank ℂ ((canonicalLine E M.Space).cohomology 2) = 0 ∨
    (∃ (μ : Type) (B : LineCocycle E M.Space μ), Subsingleton (B.Hom (canonicalLine E M.Space)) ∧
      0 < finrank ℂ (B.cohomology 2)) ∨
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → M.Space) (n : ℕ),
      IsCompactComplexSurface E Y ∧ IsCoveringMap p ∧ Surjective p ∧
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧ (∀ x, Nat.card {y : Y // p y = x} = n) ∧
      (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = canonicalOrder E M.Space ∨ n = canonicalOrder E M.Space * 3) ∧
      algebraicDimension E Y = 0 ∧ firstBettiNumber X ≤ firstBettiNumber Y ∧
      ((∃ i, 3 ≤ i ∧ Nontrivial (holomorphicCohomology E Y i)) ∨
       finrank ℂ (holomorphicCohomology E Y 2) ≠ finrank ℂ (canonicalLine E Y).sections ∨
       firstBettiNumber Y + 1 < ((2 * finrank ℂ (holomorphicCohomology E Y 1) : ℕ) : ℕ∞) ∨
       (canonicalOrder E Y = 1 ∧ firstBettiNumber Y = 3 ∧
        finrank ℂ (holomorphicCohomology E Y 1) = 2 ∧
        (¬ HasSquareImaginaryComparison E Y ∨
         ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E Y))
           (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E Y)),
           (∀ p : Y, ∃ (V : Opens Y) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
           (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E Y), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
           2 ≤ finrank ℂ (moduleCohomology N 2)))) :=
  M.algebraicDimension_zero_alternatives ha

end ComparisonOnModels

section RealSurfacePairing

open CategoryTheory Singular

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

example (a : ULift.{0} ℤ) : realCoefficient (-1) a = -(a.down : ℝ) := by
  rw [realCoefficient_apply, mul_neg_one]

example (X : Type) [TopologicalSpace X] (n : ℕ) :
    Function.Injective ((TopCat.of X).singularKronecker (R := integerCoefficients.{0})
      (M := ModuleCat.of ℤ ℝ) ℤ n) :=
  injective_singularKronecker_divisible X ℝ n

example (X : Type) [TopologicalSpace X] (n : ℕ) [Module.Finite ℤ (IntegralHomology X n)]
    (hz : finrank ℤ (IntegralHomology X n) = 0)
    (a : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ (ModuleCat.of ℤ ℝ) n) : a = 0 := by
  obtain ⟨v,hv⟩ := exists_integral_span_real_values X n
  obtain ⟨x,hx⟩ := hv a
  let : IsEmpty (Fin (finrank ℤ (IntegralHomology X n))) := by rw [hz]; infer_instance
  simpa using hx

example (X : Type) [TopologicalSpace X] (a b : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 1)
    (r s : ℝ) :
    (TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv realMultiplication
      1 1 2 rfl (toRealValues X 1 r a) (toRealValues X 1 s b) =
      toRealValues X 2 (r * s)
        ((TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
          (ModuleCat.uliftTensorSelfIso ℤ).hom 1 1 2 rfl a b) :=
  cup_toRealValues X 1 1 2 rfl a b r s

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]

variable (d : finrank ℂ E = 2)


example (a b : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ (ModuleCat.of ℤ ℝ) 2) :
    surfaceRealIntersectionForm X d a b =
      (complexFundamentalOrientation X (r := 1) d).evalFundamentalClass
        (real_dimension_of_complex (r := 1) d) (ModuleCat.of ℤ ℝ) (ContinuousMap.id X)
        ((TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
          realMultiplication 2 2 4 rfl a b) :=
  surfaceRealIntersectionForm_apply d a b

example (a b : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2) (r s : ℝ) :
    surfaceRealIntersectionForm X d (toRealValues X 2 r a) (toRealValues X 2 s b) =
      r * s * (surfaceIntersectionForm X d a b : ℝ) :=
  realIntersectionForm_toRealValues (complexFundamentalOrientation X (r := 1) d)
    (real_dimension_of_complex (r := 1) d) a b r s

example (a b : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ (ModuleCat.of ℤ ℝ) 2) :
    surfaceRealIntersectionForm X d a b = surfaceRealIntersectionForm X d b a :=
  surfaceRealIntersectionForm_comm d a b

example (a : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ (ModuleCat.of ℤ ℝ) 2)
    (ha : 0 < surfaceRealIntersectionForm X d a a) :
    ∃ (v : Fin (finrank ℤ (IntegralHomology X 2)) → (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2)
      (x : Fin (finrank ℤ (IntegralHomology X 2)) → ℝ),
      0 < ∑ i, ∑ j, x i * x j * (surfaceIntersectionForm X d (v i) (v j) : ℝ) := by
  obtain ⟨v,hv⟩ := exists_surfaceRealIntersectionForm_expansion X d
  obtain ⟨x,_,hx⟩ := hv a
  exact ⟨v,x,hx ▸ ha⟩

end RealSurfacePairing

section
open Filter Radial Metric
open scoped ENat Topology

example {ι : Type*} [Fintype ι] {f : (ι → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    jet (f + f) n = jet f n + jet f n :=
  jet_add hf hf n

example {f : (Fin 2 → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 2))
    (hb : ∀ z ∈ closedBall 0 2, ‖f z‖ ≤ 1)
    (hz : ∀ k < 3, jet f k = 0) {v : Fin 2 → ℂ} (hv : v ∈ closedBall 0 1) :
    8 * ‖f v‖ ≤ 1 := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num]
  exact norm_le_of_jet_eq_zero (r := 1) (n := 3) (B := 1) (by norm_num)
    (by simpa using hf) (by simpa using hb) hz hv

example {ι : Type*} {f g : (ι → ℂ) → ℂ} {m : MonomialOrder ι} {a b : ι →₀ ℕ}
    (hf : HasInitial m f a) (hg : HasInitial m g b) :
    HasInitial m (f ^ 2 * g) (2 • a + b) :=
  (hf.pow 2).mul hg

example {S : Set (Fin 2 →₀ ℕ)} {N : ℕ} (hb : ∀ a ∈ S, ∀ i, a i ≤ N)
    (hd : ∀ a ∈ S, ∀ (n : ℕ) (b : Fin n → Fin 2 →₀ ℕ), (∀ j, b j ∈ S) →
      LinearIndependent ℚ (fun j ↦ exponentVector (b j) - exponentVector a) → n ≤ 1) :
    Nat.card S ≤ N + 1 := by simpa using card_exponents_le hb hd

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

example {α : Type*} (S : IsCompactComplexSurface E M) (L : LineCocycle E M α) :
    ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, finrank ℂ (L.power m).sections ≤ C * (m + 1) ^ 2 := by
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [S.dimension]; decide)
  have := S.hausdorff
  have := S.compact
  simpa only [S.dimension] using L.exists_finrank_power_bound

example (S : IsCompactComplexSurface E M) {a χ : ℤ} (ha : 0 < a)
    (h : ∀ m : ℕ, 2 ≤ m → (m : ℤ) * (m - 1) * a + 2 * χ ≤
      2 * (plurigenus E M m : ℤ)) :
    kodairaDimension E M = 2 :=
  S.kodairaDimension_eq_two_of_plurigenus_estimate ha h

example (S : IsCompactComplexSurface E M) (d : ℕ)
    (h : ∃ᶠ m : ℕ in atTop, m ^ 2 ≤ plurigenus E M (d * m)) :
    kodairaDimension E M = 2 := by
  apply S.kodairaDimension_eq_two_of_quadratic (a := 1) (b := 0) (c := 1) (d := d)
    (by norm_num)
  apply h.mono
  intro m hm
  have hm' : (m : ℤ) ^ 2 ≤ plurigenus E M (d * m) := by exact_mod_cast hm
  simp only [Nat.cast_one, one_mul, add_zero]
  nlinarith

variable [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M]

example (h : kodairaDimension E M ≤ 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, plurigenus E M m ≤ C * (m + 1) := by
  simpa using plurigenus_bound_of_kodairaDimension_le E M (k := 1) (by simpa using h)

example (k : ℕ) : kodairaDimension E M ≤ (k : WithBot ℕ∞) ↔
    ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, plurigenus E M m ≤ C * (m + 1) ^ k :=
  kodairaDimension_le_iff_plurigenus_bound E M k

example : kodairaDimension E M ≤ (finrank ℂ E : WithBot ℕ∞) :=
  kodairaDimension_le_finrank E M

end

section
open scoped ENat

example {K A I : Type*} [Field K] [CommRing A] [Algebra K A] [Fintype I]
    {x : I → A} (h : AlgebraicIndependent K x) (r : I → ℕ) :
    AlgebraicIndependent K (fun i ↦ x i ^ (r i + 1)) :=
  algebraicIndependent_positive_powers h (fun _ ↦ Nat.succ_pos _)

example (k n : ℕ) :
    ∃ u : (Fin k → Fin (n + 1)) → Fin (k + 1) → ℕ,
      Function.Injective u ∧ ∀ w, ∑ i, u w i = k * n :=
  exists_homogeneous_box _ _ _ le_rfl

example {p q C : ℕ} (h : ∀ n : ℕ, (n + 1) ^ p ≤ C * (3 * n + 1) ^ q) : p ≤ q :=
  exponent_le_of_growth h

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] [ConnectedSpace M]

example (h : kodairaDimension E M = 2) :
    ∃ d : ℕ, 0 < d ∧ ∃ s : Fin 3 → canonicalPower E M (d : ℤ),
      AlgebraicIndependent ℂ (fun i ↦ canonicalTerm d (s i)) :=
  exists_independent_canonicalTerms E M
    ((nat_le_kodairaDimension_iff_trdeg E M 2).mp (by simpa using h.ge))

example {d : ℕ} (s : Fin 3 → canonicalPower E M (d : ℤ))
    (h : AlgebraicIndependent ℂ (fun i ↦ canonicalTerm d (s i))) (n : ℕ) :
    (n + 1) ^ 2 ≤ plurigenus E M (d * (2 * n)) :=
  plurigenus_lower_of_independent_terms E M s h n _ le_rfl

example (h : kodairaDimension E M = 2) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, (n + 1) ^ 2 ≤ plurigenus E M (d * n) :=
  exists_plurigenus_lower_multiples E M (by simpa using h.ge)

example (h : 0 ≤ kodairaDimension E M) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, 1 ≤ plurigenus E M (d * n) := by
  simpa using exists_plurigenus_lower_multiples E M (k := 0) (by simpa using h)

example (h : ∀ n : ℕ, (n + 1) ^ 2 ≤ plurigenus E M (12 * n)) :
    2 ≤ kodairaDimension E M := by
  simpa using (nat_le_kodairaDimension_iff_lower_multiples E M 2).mpr
    ⟨12, by decide, h⟩

example (h : kodairaDimension E M = 1) :
    ∃ B C : ℕ, 0 < B ∧ 0 < C ∧ ∀ m : ℕ,
      plurigenus E M m ≤ C * (m + 1) ∧
      (0 < plurigenus E M m → m + 1 ≤ B * plurigenus E M m) := by
  simpa using plurigenera_two_sided E M (k := 1) (by simpa using h)

end

section
open scoped ENat
open LineCocycle

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M]

example (f : Fin 3 → meromorphicFunctions E M) :
    ∃ (A : LineCocycle E M (Fin 3 → M)) (t : A.sections) (ht : Dense {x | t.val x ≠ 0})
      (s : Fin 3 → A.sections), ∀ i, meromorphicQuotient (s i) t ht = f i :=
  exists_common_denominator f

example {ι : Type*} (A : LineCocycle E M ι) (t : A.sections)
    (ht : Dense {x | t.val x ≠ 0}) :
    Function.Injective (quotientLinear t ht) :=
  injective_quotientLinear t ht

variable [CompactSpace M] [T2Space M] [ConnectedSpace M]

example {f : Fin 2 → meromorphicFunctions E M} (h : AlgebraicIndependent ℂ f) :
    ∃ L : LineCocycle E M (Fin 2 → M), ∀ n D : ℕ, 2 * n ≤ D →
      (n + 1) ^ 2 ≤ finrank ℂ (L.power D).sections :=
  exists_power_lower_of_independent_functions h

example (h : algebraicDimension E M ≤ 1) {ι : Type*} (L : LineCocycle E M ι) :
    ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, finrank ℂ (L.power m).sections ≤ C * (m + 1) := by
  simpa using L.exists_power_bound_of_algebraicDimension_le (k := 1) (by simpa using h)

example : kodairaDimension E M ≤ ((algebraicDimension E M).toENat : WithBot ℕ∞) :=
  kodairaDimension_le_algebraicDimension E M

example (h : kodairaDimension E M = 2) :
    ∃ d : ℕ, 0 < d ∧ ∃ (s : Fin 3 → canonicalPower E M (d : ℤ))
      (ht : Dense {x | (s 0).val x ≠ 0}), AlgebraicIndependent ℂ
        (fun i : Fin 2 ↦ meromorphicQuotient (L := (canonicalLine E M).power d)
          (s i.succ) (s 0) ht) :=
  (nat_le_kodairaDimension_iff_independent_ratios E M 2).mp (by simp [h])

example (S : IsCompactComplexSurface E M) (h : kodairaDimension E M = 2) :
    algebraicDimension E M = 2 :=
  S.algebraicDimension_eq_two_of_kodairaDimension h

example (S : IsCompactComplexSurface E M) (h : algebraicDimension E M = 2) :
    ∃ L : LineCocycle E M (Fin 2 → M), ∀ m : ℕ,
      (m + 1) ^ 2 ≤ 9 * finrank ℂ (L.power m).sections :=
  S.algebraicDimension_eq_two_iff_power_lower.mp h

example (S : IsCompactComplexSurface E M) {ι : Type*} (L : LineCocycle E M ι)
    (b : ℤ) (h : ∀ m : ℕ, 2 ≤ m → (m : ℤ) * (m - 1) + b ≤
      2 * (finrank ℂ (L.power (3 * m : ℕ)).sections : ℤ)) :
    algebraicDimension E M = 2 := by
  apply S.algebraicDimension_eq_two_of_quadratic L (b := b) (a := 1) (c := 2) (d := 3)
    (by decide)
  apply Filter.Eventually.frequently
  filter_upwards [Filter.eventually_ge_atTop 2] with m hm
  simpa using h m hm

end

section
open LineCocycle

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {s t : L.sections}
variable [ConnectedSpace M] (d : finrank ℂ E = 2)

example (hs : Dense {x | s.val x ≠ 0}) (ht : ∀ x, s.val x = 0 → t.val x ≠ 0) :
    ∃ C : ℕ, ∀ m : ℕ, finrank ℂ (L.power m).sections ≤ C * (m + 1) :=
  finrank_power_bound_of_disjoint hs ht

example (D : IsCompactDivisor s) (Z : Set M) (hZ : Z.Finite)
    (h : ∀ x ∉ Z, ∃ v : L.sections, v.val x ≠ 0) :
    ∃ t : L.sections, (commonZeros s t).Finite :=
  D.exists_finite_commonZeros_of_generated d hZ h

example (ha : algebraicDimension E M = 2) :
    ∃ (A : LineCocycle E M (Fin 2 → M)) (s t : A.sections),
      Dense {x | s.val x ≠ 0} ∧ (commonZeros s t).Finite ∧ (commonZeros s t).Nonempty :=
  (algebraicDimension_eq_two_iff_pencil d).mp ha

example (hs : s ≠ 0) (hp : 0 < L.intersectionNumber d L) :
    algebraicDimension E M = 2 :=
  algebraicDimension_eq_two_of_effective d (L.dense_nonzero hs) hp

example (hs : s ≠ 0) (hp : 0 < L.intersectionNumber d L) (B : LineCocycle E M M) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ v : (B.tensor (L.power n)).sections, v ≠ 0 :=
  eventually_nonzero_twist d B (L.dense_nonzero hs) hp

example (ha : algebraicDimension E M = 2) :
    PicardGroup.riemannRochSubgroup (X := M) d = ⊤ :=
  riemannRochSubgroup_eq_top_of_algebraicDimension_two d ha

example (ha : algebraicDimension E M = 2) (m : ℤ) :
    2 * ((L.power m).holomorphicEulerChar - structureEulerChar E M) =
      m ^ 2 * L.intersectionNumber d L -
        m * (canonicalLine E M).intersectionNumber d L :=
  surfaceRiemannRoch_power_of_algebraicDimension_two d ha L m

example (ha : algebraicDimension E M = 2) :
    Subsingleton (L.cohomology 3) ↔ Subsingleton (holomorphicCohomology E M 3) :=
  subsingleton_higher_iff_of_algebraicDimension_two d ha L 3 le_rfl

example (ha : algebraicDimension E M = 2) (m : ℕ) :
    (m : ℤ) * (m - 1) * (canonicalLine E M).intersectionNumber d (canonicalLine E M) +
        2 * (1 - finrank ℂ (holomorphicCohomology E M 1) +
          finrank ℂ (holomorphicCohomology E M 2) : ℤ) ≤
      2 * ((plurigenus E M m : ℤ) + finrank ℂ (((canonicalLine E M).power m).cohomology 2)) :=
  plurigenus_estimate_with_second_cohomology d ha m

end

section
open LineCocycle
open scoped RiemannSphere

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {κ : Type*} {K : LineCocycle E M κ} {s : L.sections} {t : K.sections}
variable [ConnectedSpace M]
variable (d : finrank ℂ E = 2) (hm : IsMinimalSurface E M)

example (h : L.IsNefOnCurves d) (ht : Dense {x | t.val x ≠ 0}) :
    0 ≤ L.intersectionNumber d K :=
  h.intersection_nonneg ht

example {u : L.sections} (hf : (commonZeros s u).Finite) : L.IsNefOnCurves d :=
  isNefOnCurves_of_pencil d hf

example (hk : kodairaDimension E M ≠ ⊥) (hs : s ≠ 0)
    (h : (canonicalLine E M).intersectionNumber d L < 0) :
    ∃ i : RiemannSphere → M, IsExceptionalCurveOfFirstKind E i ∧ Set.range i ∈ divisorComponents s :=
  exists_exceptional_component_of_negative_canonical d hk (L.dense_nonzero hs) h

example (hk : kodairaDimension E M ≠ ⊥) (hs : s ≠ 0) :
    0 ≤ (canonicalLine E M).intersectionNumber d L :=
  (hm.canonical_isNefOnCurves hk).intersection_nonneg (L.dense_nonzero hs)

example (h : L.IsNefOnCurves d) (g : K.IsNefOnCurves d) (ht : t ≠ 0)
    (he : DividesSection s t) : L.intersectionNumber d L ≤ K.intersectionNumber d K :=
  h.square_le_of_divides g (K.dense_nonzero ht) he

example (h : kodairaDimension E M ≠ ⊥) (hp : 0 < canonicalSquare M d) :
    kodairaDimension E M = 2 :=
  kodairaDimension_eq_two_of_canonicalSquare_pos d h hp

example (h : kodairaDimension E M ≠ ⊥) :
    kodairaDimension E M = 2 ↔ 0 < canonicalSquare M d :=
  hm.kodairaDimension_eq_two_iff h

example (h : kodairaDimension E M = 1) : canonicalSquare M d = 0 :=
  hm.canonicalSquare_eq_zero_of_kodairaDimension_lt_two
    (kodairaDimension_nonneg_iff.mp (by simp [h])) (by simp [h])

example (h : kodairaDimension E M = 2) :
    ∃ B C : ℕ, 0 < B ∧ 0 < C ∧ ∀ᶠ m : ℕ in Filter.atTop,
      (m + 1) ^ 2 ≤ B * plurigenus E M m ∧ plurigenus E M m ≤ C * (m + 1) ^ 2 :=
  eventually_quadratic_of_kodairaDimension_two d h

example (h : kodairaDimension E M = 2) (f : Fin 4 → meromorphicFunctions E M) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ (v : canonicalPower E M (n : ℤ)) (hv : Dense {x | v.val x ≠ 0})
      (u : Fin 4 → canonicalPower E M (n : ℤ)), ∀ i, meromorphicQuotient
        (L := (canonicalLine E M).power n) (u i) v hv = f i :=
  eventually_canonical_denominator_of_kodairaDimension_two d h f

end

section
open LineCocycle CurveDivisor
open scoped ENat

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable (d : finrank ℂ E = 2) (hm : IsMinimalSurface E M) (P : MinimalModel E M)
  {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ}

example (h : L.IsNefOnCurves d) (g : K.IsNefOnCurves d) {s : L.sections} {t : K.sections}
    (ht : t ≠ 0) (he : DividesSection s t) (hz : K.intersectionNumber d K = 0) :
    (L.homLine K).intersectionNumber d (L.homLine K) = 0 :=
  (h.fixed_part_intersections g (K.dense_nonzero ht) he hz).2.2

example (hK : (canonicalLine E M).IsNefOnCurves d)
    (hL : (canonicalLine E M).intersectionNumber d L = 0)
    (h : L.IsNefOnCurves d) (hz : L.intersectionNumber d L = 0)
    (hr : 1 < finrank ℂ L.sections) : IsEllipticSurface E M :=
  isEllipticSurface_of_isotropic_system d hK hL h hz hr

example (hz : canonicalSquare M d = 0) {m : ℕ} (hr : 1 < plurigenus E M m) :
    IsEllipticSurface E M :=
  hm.isEllipticSurface_of_plurigenus hz hr

example (hk : kodairaDimension E M = 1) : IsProperlyEllipticSurface E M :=
  (isProperlyEllipticSurface_iff (M := M) (E := E)).mpr
    ⟨⟨inferInstance,inferInstance,inferInstance,inferInstance,d⟩,hk⟩

example (hp : 0 < kodairaDimension E M) :
    IsProperlyEllipticSurface E M ↔ canonicalSquare P.Space P.finrank = 0 :=
  P.isProperlyEllipticSurface_iff_zero hp

example (hn : kodairaDimension E M ≠ ⊥) :
    IsSurfaceOfGeneralType E M ↔ 0 < canonicalSquare P.Space P.finrank :=
  P.isSurfaceOfGeneralType_iff_pos hn

example (h : IsSurfaceOfGeneralType E M) : algebraicDimension E M = 2 :=
  h.algebraicDimension_eq_two

example (h : IsProperlyEllipticSurface E M) : ¬ IsSurfaceOfGeneralType E M :=
  h.not_generalType

example (h : IsCompactComplexSurface E M) (hk : 0 < kodairaDimension E M) :
    IsProperlyEllipticSurface E M ∨ IsSurfaceOfGeneralType E M :=
  h.classification_of_kodairaDimension_pos hk

example (hk : 0 < kodairaDimension E M) : ∀ᶠ m : ℕ in Filter.atTop, 0 < plurigenus E M m :=
  eventually_plurigenus_pos_of_kodairaDimension_pos d hk

example (k : ℕ) (hp : 0 < k) : kodairaDimension E M = (k : WithBot ℕ∞) ↔
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ m : ℕ in Filter.atTop,
      a * (m : ℝ) ^ k < plurigenus E M m ∧ (plurigenus E M m : ℝ) < b * (m : ℝ) ^ k :=
  kodairaDimension_eq_iff_strict_growth_of_surface d hp

example (h : IsEnriquesSurface E M) : kodairaDimension E M = 0 ∧ algebraicDimension E M ≠ 1 :=
  ⟨h.kodairaDimension_eq_zero,h.algebraicDimension_ne_one⟩

example (h : IsBiellipticSurface E M) : algebraicDimension E M = 2 ∧ kodairaDimension E M = 0 :=
  ⟨h.algebraicDimension_eq_two,h.kodairaDimension_eq_zero⟩

example (h : IsKodairaSurface E M) : 0 < algebraicDimension E M ∧ kodairaDimension E M = 0 :=
  ⟨h.algebraicDimension_pos,h.kodairaDimension_eq_zero⟩

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]

example {p : P.Space → B} (h : IsEllipticFibration E p) :
    IsEllipticFibration E (p ∘ P.projection) :=
  h.comp_blowdownSequence P.sequence

example {p : M → B} (h : IsEllipticFibration E p) (hr : IsRelativelyMinimal E p)
    (hp : 0 < ellipticDegree h.holomorphic h.surjective) :
    let Q := multipleFibreCorrection h.holomorphic h.surjective
    let l := 2 * (curveGenus B : ℤ) - 2 + structureEulerChar E M
    let N := commonDenominator Q
    ∀ᶠ m : ℕ in Filter.atTop, (plurigenus E M (m + N) : ℤ) = plurigenus E M m + roundedDegree Q l N :=
  (h.eventually_plurigenus_of_pos hr hp).mono (fun _ h ↦ h.2.2)

end

section
open LineCocycle CurveDivisor
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Function.Surjective p) (b : B)
variable (d : finrank ℂ E = 2)
  {ι : Type} {A : LineCocycle E M ι} {s t : A.sections}
  {κ : Type*} {K : LineCocycle E M κ}

example (ht : t ≠ 0) (hf : (commonZeros t s).Finite) (ha : 0 < A.intersectionNumber d A)
    (n : ℕ) (hk : A.intersectionNumber d K < n) :
    finrank ℂ K.sections ≤ n * (n + finrank ℂ ((A.power (-1)).cohomology 1)) :=
  finrank_bound_of_intersection_lt d ht hf ha n K hk

example (ht : t ≠ 0) (hf : (commonZeros t s).Finite) (ha : 0 < A.intersectionNumber d A)
    (hg : ∀ C : ℕ, ∃ n : ℕ, C < finrank ℂ (K.power n).sections) :
    0 < A.intersectionNumber d K :=
  intersection_pos_of_unbounded_sections d ht hf ha hg

example (h : IsSurfaceOfGeneralType E M)
    (hn : K.IsNefOnCurves d) (hg : ∀ C : ℕ, ∃ n : ℕ, C < finrank ℂ (K.power n).sections) :
    0 < (canonicalLine E M).intersectionNumber d K :=
  hn.canonical_intersection_pos d hg h

example : ((line (point b)).pullback hp).IsNefOnCurves d :=
  isNefOnCurves_fibre hp hs b d

example (h : IsSurfaceOfGeneralType E M) :
    2 ≤ arithmeticGenus (fibreDivisorSection hp b) :=
  h.two_le_arithmeticGenus_fibre hp hs b

example (h : IsSurfaceOfGeneralType E M) (e : E ≃ₗ[ℂ] ℂ × ℂ)
    (hd : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : IsConnected (p ⁻¹' {b})) : 2 ≤ (regularFibreAtlas e hp b hd).genus :=
  h.two_le_genus_regularFibre hp hs b e hd hc

example (h : IsEllipticSurface E M) : kodairaDimension E M ≤ 1 :=
  h.kodairaDimension_le_one

example (hg : arithmeticGenus (fibreDivisorSection hp b) = 0) : kodairaDimension E M = ⊥ :=
  kodairaDimension_eq_bot_of_arithmeticGenus_fibre_nonpos hp hs b d hg.le

example : algebraicDimension E M = 2 ↔
    ∃ S : Set M, IsAnalyticHypersurface E S ∧ IsIrreducibleAnalyticSubset E S ∧
      ∃ Y : CompactNormalization E S, Function.Surjective (p ∘ Y.map) :=
  algebraicDimension_eq_two_iff_horizontal_curve hp hs d

end

section
open LineCocycle
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι μ : Type*} {L : LineCocycle E M ι} {A : LineCocycle E M μ}
  {d : finrank ℂ E = 2}
variable (ha : algebraicDimension E M = 2)
  (h : (canonicalLine E M).IsNefOnCurves d)
  (hn : ¬ (canonicalLine E M).IsTorsion)

example {s : L.sections} (hs : s ≠ 0) {x : M} (hx : s.val x = 0) :
    ∀ᶠ n : ℕ in Filter.atTop, finrank ℂ ((L.power n).homLine A).sections = 0 :=
  eventually_finrank_homLine_pow_zero hs hx A

example (g : L.IsNefOnCurves d) (hu : ¬ L.IsTorsion) :
    (∀ e : ℤ, e < 0 → finrank ℂ (L.power e).sections = 0) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  g.negative_powers_or_second_excess ha hu

example : (∀ m : ℕ, 2 ≤ m → finrank ℂ (((canonicalLine E M).power m).cohomology 2) = 0) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  second_pluricanonical_or_excess ha h hn

example :
    (∀ m : ℕ, 2 ≤ m → (m : ℤ) * (m - 1) * canonicalSquare M d +
      2 * structureEulerChar E M ≤ 2 * (plurigenus E M m : ℤ)) ∨
      (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ q : ℕ, 3 ≤ q ∧ Nontrivial (holomorphicCohomology E M q) :=
  plurigenus_estimate_euler_or_excess ha h hn

example (g : A.IsNefOnCurves d) (hb : 0 < L.intersectionNumber d L)
    (hp : 0 < A.intersectionNumber d L) :
    (∀ᶠ n : ℕ in Filter.atTop, 0 < finrank ℂ (L.power n).sections) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  g.positive_square_or_excess ha hb hp

example (g : L.IsNefOnCurves d) :
    0 ≤ L.intersectionNumber d L ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  g.square_nonneg_or_excess ha

example : IsMinimalSurface E M := isMinimalSurface_of_canonical_isNefOnCurves h

example (hk : kodairaDimension E M ≠ ⊥) :
    IsMinimalSurface E M ↔ (canonicalLine E M).IsNefOnCurves d :=
  isMinimalSurface_iff_canonical_isNefOnCurves d hk

example (hp : 0 < canonicalSquare M d) :
    kodairaDimension E M = 2 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  kodairaDimension_two_or_excess_of_canonicalSquare_pos ha h hp

example (hk : kodairaDimension E M = ⊥) :
    (canonicalSquare M d = 0 ∧ ¬ (canonicalLine E M).IsTorsion ∧
      finrank ℂ (holomorphicCohomology E M 2) = 0 ∧
      1 ≤ finrank ℂ (holomorphicCohomology E M 1)) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  canonical_zero_case_or_excess ha h hk

end

section
open LineCocycle
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι μ : Type*} {L : LineCocycle E M ι} {A : LineCocycle E M μ}
  {d : finrank ℂ E = 2}
variable {κ : Type*} {B : LineCocycle E M κ}
variable (hx : algebraicDimension E M = 2) (ha : 0 < A.intersectionNumber d A)

example (ho : A.intersectionNumber d L = 0) :
    L.intersectionNumber d L ≤ 0 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  orthogonal_nonpos_or_excess hx ha ho

example : A.intersectionNumber d A * L.intersectionNumber d L ≤ (A.intersectionNumber d L) ^ 2 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  index_inequality_or_excess hx ha L

example (he : A.intersectionNumber d A * L.intersectionNumber d L = (A.intersectionNumber d L) ^ 2) :
    A.intersectionNumber d A * L.intersectionNumber d B =
      A.intersectionNumber d L * A.intersectionNumber d B ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  proportional_or_excess_of_index_eq hx ha he B

example : (A.intersectionNumber d A * L.intersectionNumber d L = (A.intersectionNumber d L) ^ 2 ↔
      ∀ B : LineCocycle E M M, A.intersectionNumber d A * L.intersectionNumber d B =
      A.intersectionNumber d L * A.intersectionNumber d B) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  index_eq_iff_or_excess hx ha L

example (ho : A.intersectionNumber d L = 0)
    {s : L.sections} (hs : s ≠ 0) {x : M} (hz : s.val x = 0) :
    L.intersectionNumber d L < 0 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  orthogonal_negative_or_excess hx ha ho hs hz

example (hl : L.intersectionNumber d L = 0)
    (hb : B.intersectionNumber d B = 0) (ho : L.intersectionNumber d B = 0)
    {τ : Type*} (J : LineCocycle E M τ) :
    A.intersectionNumber d B * L.intersectionNumber d J =
      A.intersectionNumber d L * B.intersectionNumber d J ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  isotropic_proportional_or_excess hx ha hl hb ho J

example (hl : 0 < L.intersectionNumber d L) {m : ℕ} (hm : 0 < m)
    {s : (L.power m).sections} (hs : s ≠ 0) :
    ∃ B C : ℕ, 0 < B ∧ 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (n + 1) ^ 2 ≤ B * finrank ℂ (L.power n).sections ∧
        finrank ℂ (L.power n).sections ≤ C * (n + 1) ^ 2 :=
  quadratic_power_of_effective hl hm hs

example (h : A.IsNefOnCurves d) (hl : 0 < L.intersectionNumber d L) :
    (0 < A.intersectionNumber d L ∧ (∀ n : ℤ, n < 0 → finrank ℂ (L.power n).sections = 0) ∧
      (∃ B C : ℕ, 0 < B ∧ 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (n + 1) ^ 2 ≤ B * finrank ℂ (L.power n).sections ∧
        finrank ℂ (L.power n).sections ≤ C * (n + 1) ^ 2)) ∨
    (A.intersectionNumber d L < 0 ∧ (∀ n : ℤ, 0 < n → finrank ℂ (L.power n).sections = 0) ∧
      (∃ B C : ℕ, 0 < B ∧ 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (n + 1) ^ 2 ≤ B * finrank ℂ (L.power (-(n : ℤ))).sections ∧
        finrank ℂ (L.power (-(n : ℤ))).sections ≤ C * (n + 1) ^ 2)) ∨
    ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  h.positive_side_or_excess hx hl ha

end

section
open LineCocycle CurveDivisor
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
  (ha : algebraicDimension E M = 2)
  (h : (canonicalLine E M).IsNefOnCurves d)
  (hk : kodairaDimension E M = ⊥)
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [Nontrivial B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hs : Function.Surjective p) (b : B)
variable {ι : Type*} {L : LineCocycle E M ι}

example [CompactSpace B] [ConnectedSpace B] (A : LineCocycle ℂ B ι) :
    (A.pullback hp).IsNefOnCurves d ↔ algebraicDimension E M ≤ 1 ∨ 0 ≤ A.degree :=
  isNefOnCurves_pullback_iff hp hs d A

example (f : IsEllipticSurface E M) :
    (canonicalLine E M).IsNefOnCurves d ↔ IsMinimalSurface E M ∧ kodairaDimension E M ≠ ⊥ :=
  f.canonical_isNefOnCurves_iff ha

example (f : IsEllipticSurface E M) :
    (canonicalLine E M).IsNefOnCurves d ↔
      IsMinimalSurface E M ∧ (algebraicDimension E M ≤ 1 ∨ kodairaDimension E M ≠ ⊥) :=
  f.canonical_curve_test

example (hc : ∀ c, IsConnected (p ⁻¹' {c})) :
    IsEllipticFibration E p ↔ arithmeticGenus (fibreDivisorSection hp b) = 1 :=
  isEllipticFibration_iff_arithmeticGenus_one hp hc b d

example : 2 ≤ arithmeticGenus (fibreDivisorSection hp b) :=
  two_le_arithmeticGenus_fibre_of_nef_of_bot ha h hk hp hs b

example (e : E ≃ₗ[ℂ] ℂ × ℂ)
    (hd : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : IsConnected (p ⁻¹' {b})) : 2 ≤ (regularFibreAtlas e hp b hd).genus :=
  two_le_genus_regularFibre_of_nef_of_bot ha h hk hp hs b e hd hc

example (hr : 1 < finrank ℂ L.sections) :
    0 < (canonicalLine E M).intersectionNumber d L :=
  canonical_intersection_pos_of_curve_map ha h hk hp hs hr

example (hsq : canonicalSquare M d = 0)
    (hz : (canonicalLine E M).intersectionNumber d L = 0) (n m : ℤ) :
    finrank ℂ ((L.power n).tensor ((canonicalLine E M).power m)).sections ≤ 1 :=
  finrank_canonical_twist_le_one_of_curve_map ha h hk hp hs hsq hz n m

example (hl : algebraicDimension E M ≤ 1) :
    IsMinimalSurface E M ↔ (canonicalLine E M).IsNefOnCurves d :=
  isMinimalSurface_iff_of_algebraicDimension_le_one d hl

example (hm : IsMinimalSurface E M)
    (hn : ¬ (canonicalLine E M).IsNefOnCurves d) :
    algebraicDimension E M = 2 ∧ kodairaDimension E M = ⊥ :=
  hm.dimensions_of_not_canonical_nef hn

end

section
open LineCocycle TopologicalSpace
open scoped RiemannSphere Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X Y : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  [ConnectedSpace X] [ConnectedSpace Y] {p : X → Y}
variable (h : IsModificationOffFinite E p) (d : 2 ≤ finrank ℂ E)

example {ι : Type*} (L : LineCocycle E X ι) (b : Y) :
    ∃ U : Opens Y, b ∈ U ∧ ∃ s : L.sectionsOn (fibreTube h.holomorphic.continuous U),
      ∀ V : Opens Y, ∀ j : V ≤ U, b ∈ V →
        L.restrictSections (fibreTube_mono h.holomorphic.continuous j) s ≠ 0 :=
  h.exists_nonzero_tube_section L b

example (u : meromorphicFunctions E X) :
    ∃ f : meromorphicFunctions E Y,
      meromorphicFunctions.pullback h.holomorphic h.surjective f = u :=
  (h.meromorphicPullback_bijective d).surjective u

example (f : meromorphicFunctions E Y) :
    h.meromorphicEquiv d f = meromorphicFunctions.pullback h.holomorphic h.surjective f :=
  h.meromorphicEquiv_apply d f

example : algebraicDimension E X = algebraicDimension E Y :=
  h.algebraicDimension_eq d

example (e : E ≃L[ℂ] ℂ × ℂ) (a : X) :
    algebraicDimension E (PointBlowup e a) = algebraicDimension E X :=
  PointBlowup.algebraicDimension_eq e a

example (hs : IsPointBlowdown E p) : algebraicDimension E X = algebraicDimension E Y :=
  hs.algebraicDimension_eq

example {n : ℕ} (hs : IsBlowdownSequence E n p) :
    algebraicDimension E X = algebraicDimension E Y :=
  hs.algebraicDimension_eq

example (M : MinimalModel E X) :
    algebraicDimension E X = algebraicDimension E M.Space ∧
      kodairaDimension E X = kodairaDimension E M.Space :=
  ⟨M.algebraicDimension_eq,M.kodairaDimension_eq⟩

example (M : MinimalModel E X) (f : meromorphicFunctions E M.Space) :
    M.meromorphicEquiv.symm (meromorphicFunctions.pullback M.holomorphic M.surjective f) = f :=
  M.meromorphicEquiv.symm_apply_apply f

end

section
open LineCocycle CurveDivisor Function
variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (e : Basis (Fin 2) ℂ E) (s t : L.sections)
variable {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y] {i : Y → X} {b : B}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  (hc : ∀ y, p (i y) = b)
  (hr : ∀ y, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p (i y)))
variable [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,F) ∞ Y] [PreconnectedSpace Y]

example {a : ι} {x : X} (hx : x ∈ L.domain a) :
    L.coeff s.val a x • modelDifferential E ℂ (L.coeff t.val a) x -
      L.coeff t.val a x • modelDifferential E ℂ (L.coeff s.val a) x =
      L.factor (L.indexAt x) a x ^ 2 • sectionBracket s t x :=
  sectionBracket_change s t hx

example (y : Y) :
    sectionBracket (L.pullbackSections hi s) (L.pullbackSections hi t) y =
      (sectionBracket s t (i y)).comp (modelDifferential F E i y) :=
  sectionBracket_pullback hi s t y

example (x : X) :
    (relativeWronskian hp e s t).val x =
      planeWedge e (modelDifferential E ℂ p x) (sectionBracket s t x) :=
  relativeWronskian_apply hp e s t x

example (h : relativeWronskian hp e s t = 0) {y : Y} (hs : s.val (i y) ≠ 0) :
    L.pullbackSections hi t = (t.val (i y) / s.val (i y)) • L.pullbackSections hi s :=
  eq_smul_on_fibre_of_relativeWronskian_eq_zero hp e s t hi hc hr h hs

example (hj : Injective (L.pullbackSections hi)) (hs : s ≠ 0) :
    LinearMap.ker (relativeWronskian hp e s) = Submodule.span ℂ {s} :=
  ker_relativeWronskian_eq_span hp e s hi hc hr hj hs

example [FiniteDimensional ℂ L.sections] [FiniteDimensional ℂ (L.wronskianLine hp).sections]
    (hj : Injective (L.pullbackSections hi)) :
    finrank ℂ L.sections ≤ finrank ℂ (L.wronskianLine hp).sections + 1 :=
  finrank_le_wronskianLine_add_one L hp e hi hc hr hj

end

section
open LineCocycle CurveDivisor Function
variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [ConnectedSpace B] [CompactSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (b : B) (hr : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {b}))
variable (d : finrank ℂ E = 2)

example {ι : Type*} (A : LineCocycle E X ι) (hn : Subsingleton A.sections) :
    let L := ((line (point b)).pullback hp).tensor A
    finrank ℂ L.sections ≤ finrank ℂ (L.wronskianLine hp).sections + 1 :=
  finrank_add_fibre_le hp b hr hc d A hn

example (m : ℤ) :
    let K := canonicalLine E X
    let F := (line (point b)).pullback hp
    K.intersectionNumber d ((F.tensor (K.power m)).wronskianLine hp) =
      (2 * m + 1) * canonicalSquare X d + (4 - 2 * (curveGenus B : ℤ)) *
        K.intersectionNumber d F :=
  canonical_intersection_wronskian_add_fibre hp b d m

end

section
open LineCocycle CurveDivisor Function
variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (e : Basis (Fin 2) ℂ E) (s t : L.sections)
example (x : X) (hd : modelDifferential E ℂ p x = e.coord 0)
    (hb : sectionBracket s t x = e.coord 1) :
    (relativeWronskian hp e s t).val x = 1 := by
  rw [relativeWronskian_apply, hd, hb, planeWedge_coord]

end

section
open Function LineCocycle CurveDivisor
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
  (ha : algebraicDimension E M = 2)
  (h : (canonicalLine E M).IsNefOnCurves d)
  (hk : kodairaDimension E M = ⊥)
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [Nontrivial B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hs : Surjective p) (b : B)
variable (hr : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : IsConnected (p ⁻¹' {b}))
variable (hz : canonicalSquare M d = 0) (hg : 2 ≤ curveGenus B)

example : let F := (line (point b)).pullback hp
    F.intersectionNumber d F = 0 :=
  fibre_line_square_zero hp hs b d

example (m : ℤ) :
    let K := canonicalLine E M
    let F := (line (point b)).pullback hp
    finrank ℂ ((F.tensor (K.power m)).wronskianLine hp).sections ≤ 1 :=
  finrank_wronskianLine_le_one_of_high_genus ha h hk hp hs b hz hg m

example {m : ℕ} (hm : 0 < m) :
    finrank ℂ (((line (point b)).pullback hp).tensor ((canonicalLine E M).power m)).sections ≤ 2 :=
  finrank_canonical_add_fibre_le_two ha h hk hp hs b hz hg hr hc hm

example {m : ℕ} (hm : finrank ℂ (holomorphicCohomology E M 1) + 2 ≤ m) :
    let L := ((line (point b)).pullback hp).tensor ((canonicalLine E M).power m)
    finrank ℂ (L.homLine (canonicalLine E M)).sections = 0 ∧ 0 < finrank ℂ (L.cohomology 2) :=
  ⟨finrank_dual_canonical_twist_eq_zero hz h
      (canonical_intersection_fibre_pos_of_nef_of_bot ha h hk hp hs b) (m : ℤ),
    second_canonical_add_fibre_pos ha h hk hp hs b hz hg hr hc hm⟩

example : curveGenus B ≤ 1 ∨ ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  curveGenus_le_one_or_excess ha h hk hp hs

example : kodairaDimension E M ≠ ⊥ ∨ ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  kodairaDimension_ne_bot_or_excess_of_high_genus ha h hp hs hg

example [CompactSpace B] [ConnectedSpace B] {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ) ∞ C] [CompactSpace C] [T2Space C] [ConnectedSpace C]
    {r : C → B} (hr : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ r) (hs : Surjective r) :
    curveGenus B ≤ curveGenus C :=
  curveGenus_le_of_surjective hr hs

end

section
open BinaryIntersection

example (r N : ℝ) (h : 0 < r) :
    ∃ n m : ℤ, 0 < n ∧ 0 < m ∧ N < n ∧
      0 ≤ (m : ℝ) - n * r ∧ (m : ℝ) - n * r < 1 / 4 :=
  exists_upper_approximation h N

example : ∃ r : ℝ, 0 < r ∧ 5 + 2 * (-2) * r + 0 * r ^ 2 = 0 ∧
    0 < 5 + (-2) * r ∧ -2 + 0 * r < 0 :=
  exists_boundary_slope (by norm_num) (by norm_num) (by norm_num)

example (T : ℤ) (N : ℝ) :
    ∃ n m : ℤ, 0 < n ∧ 0 < m ∧ N < n ∧ 0 < 2 * n + -1 * m ∧ -1 * n + -1 * m < 0 ∧
      n * (2 * n + -1 * m) + m * (-1 * n + -1 * m) ≤ 0 ∧
      T < n * (2 * n + -1 * m) + m * (-1 * n + -1 * m) - (-1 * n + -1 * m) :=
  exists_pair_of_strict_index (by norm_num) (by norm_num) (by norm_num) T N

end

section
open LineCocycle
open scoped RiemannSphere
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}
  {d : finrank ℂ E = 2}
  (hm : IsMinimalSurface E M) (ha : algebraicDimension E M = 2) (h : H.IsNefOnCurves d)
  (hp : 0 < H.intersectionNumber d H)
  (hk : (canonicalLine E M).intersectionNumber d H < 0)
  (hi : H.intersectionNumber d H * canonicalSquare M d <
    ((canonicalLine E M).intersectionNumber d H) ^ 2)

example {S : Set M} {s : L.sections} (hr : L.IsReducedSection s S)
    (hc : IsIrreducibleAnalyticSubset E S)
    (hn : (canonicalLine E M).intersectionNumber d L < 0) :
    L.IsNefOnCurves d :=
  hr.isNefOnCurves_of_canonical_neg hm hc hn

example {n m : ℤ} (hn : 0 ≤ n) (hp : 0 ≤ m)
    {s : ((H.power n).tensor ((canonicalLine E M).power m)).sections} (hs : s ≠ 0) :
    ((H.power n).tensor ((canonicalLine E M).power m)).IsNefOnCurves d :=
  h.adjoint_of_effective hm hn hp (dense_nonzero hs)

example (hl : 0 ≤ H.intersectionNumber d L) :
    finrank ℂ (L.homLine (canonicalLine E M)).sections = 0 :=
  h.finrank_hom_canonical_zero_of_nonneg hk hl

example (t : ℕ) (N : ℝ) :
    (∃ n m : ℤ, 0 < n ∧ 0 < m ∧ N < n ∧
        let D := (H.power n).tensor ((canonicalLine E M).power m)
        0 < H.intersectionNumber d D ∧ (canonicalLine E M).intersectionNumber d D < 0 ∧
          D.IsNefOnCurves d ∧ D.intersectionNumber d D = 0 ∧ t < finrank ℂ D.sections) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  h.exists_isotropic_adjoint_or_excess hm ha hp hk hi t N

example (hl : L.IsNefOnCurves d) (hz : L.intersectionNumber d L = 0)
    (hn : (canonicalLine E M).intersectionNumber d L < 0)
    {s : L.sections} (D : IsCompactDivisor s) :
    ∃ i : ↥(divisorComponents s),
      let A := (D.component i).reducedLine
      L.intersectionNumber d A = 0 ∧ A.intersectionNumber d A = 0 ∧
        (canonicalLine E M).intersectionNumber d A = -2 ∧
        ∃ f : RiemannSphere → M, IsEmbeddedRationalCurve E f ∧
          range f = i.val ∧ HasNormalDegree E f 0 :=
  hl.exists_rational_component hm hz hn D

example : (∃ (f : RiemannSphere → M) (hf : IsEmbeddedRationalCurve E f),
      HasNormalDegree E f 0 ∧ 0 < H.degreeOnCurve hf.holomorphic ∧
      IsGreatest {u : ℝ | ∀ (T : Set M) (A : IsAnalyticHypersurface E T),
        IsIrreducibleAnalyticSubset E T →
          0 ≤ (H.intersectionNumber d A.reducedLine : ℝ) +
            u * (canonicalLine E M).intersectionNumber d A.reducedLine}
        (H.degreeOnCurve hf.holomorphic / (2 : ℝ))) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  h.half_integral_threshold_or_excess hm ha hp hk hi

end

section
open LineCocycle
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}
  {d : finrank ℂ E = 2}
  (hm : IsMinimalSurface E M) (ha : algebraicDimension E M = 2) (h : H.IsNefOnCurves d)
  (hp : 0 < H.intersectionNumber d H)
  (hk : (canonicalLine E M).intersectionNumber d H < 0)
  (hi : H.intersectionNumber d H * canonicalSquare M d <
    ((canonicalLine E M).intersectionNumber d H) ^ 2)

example {s : L.sections} {u : H.sections} (hs : s ≠ 0)
    (hz : L.intersectionNumber d L = 0) (hn : (canonicalLine E M).intersectionNumber d L < 0)
    (ho : L.intersectionNumber d H = 0) (hi : H.intersectionNumber d H = 0)
    (hu : u ≠ 0) {x : M} (hx : u.val x = 0) :
    (canonicalLine E M).intersectionNumber d H < 0 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  canonical_neg_of_orthogonal_isotropic_or_excess ha hz hn hs ho hi hu hx

example (g : L.IsNefOnCurves d) (hz : L.intersectionNumber d L = 0)
    (hk : (canonicalLine E M).intersectionNumber d L < 0)
    {s t : L.sections} (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s) :
    (∃ (A : LineCocycle E M M) (p q : A.sections) (b : A.Hom L),
      b.mapSections q = s ∧ b.mapSections p = t ∧
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
      A.intersectionNumber d A = 0 ∧ A.intersectionNumber d (A.homLine L) = 0 ∧
      (A.homLine L).intersectionNumber d (A.homLine L) = 0 ∧
      (canonicalLine E M).intersectionNumber d A < 0) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  g.exists_free_negative_factor_or_excess ha hz hk hs hn

example :
    (∃ (A : LineCocycle E M M) (p q : A.sections),
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
        A.intersectionNumber d A = 0 ∧ (canonicalLine E M).intersectionNumber d A < 0) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  h.exists_negative_pencil_of_strict_index_or_excess hm ha hp hk hi

example (hz : H.intersectionNumber d H = 0) (t : ℕ) :
    (∃ m : ℕ, 0 < m ∧ t < finrank ℂ (H.power m).sections) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  h.many_sections_of_isotropic_or_excess ha hz hk t

example (hz : H.intersectionNumber d H = 0) :
    (∃ (A : LineCocycle E M M) (p q : A.sections),
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
        A.intersectionNumber d A = 0 ∧ (canonicalLine E M).intersectionNumber d A < 0) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  h.exists_negative_pencil_of_isotropic_or_excess ha hz hk

example :
    (∃ (A : LineCocycle E M M) (p q : A.sections),
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
        A.intersectionNumber d A = 0 ∧ (canonicalLine E M).intersectionNumber d A < 0) ∨
    (0 < H.intersectionNumber d H ∧
      ∀ B : LineCocycle E M M, H.intersectionNumber d H *
        (canonicalLine E M).intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d H * H.intersectionNumber d B) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  h.negative_pencil_or_proportional_or_excess hm ha hk

example (hn : ¬ (canonicalLine E M).IsNefOnCurves d) :
    (∃ (A : LineCocycle E M M) (p q : A.sections),
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
        A.intersectionNumber d A = 0 ∧ (canonicalLine E M).intersectionNumber d A < 0) ∨
    (∃ (S : Set M) (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S ∧
      let H := C.reducedLine
      H.IsNefOnCurves d ∧ (canonicalLine E M).intersectionNumber d H < 0 ∧
      (0 < H.intersectionNumber d H ∧
      ∀ B : LineCocycle E M M, H.intersectionNumber d H *
        (canonicalLine E M).intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d H * H.intersectionNumber d B)) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  negative_pencil_or_proportional_curve_or_excess hm hn

example (hn : ¬ (canonicalLine E M).IsNefOnCurves d)
    (hz : canonicalSquare M d ≤ 0) :
    (∃ (A : LineCocycle E M M) (p q : A.sections),
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
        A.intersectionNumber d A = 0 ∧ (canonicalLine E M).intersectionNumber d A < 0) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  exists_negative_pencil_of_canonicalSquare_nonpos_or_excess hm hn hz

end

section
open LineCocycle RiemannSphere Function CurveDivisor
open scoped RiemannSphere
variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι}
  (s t : L.sections) (h : commonZeros s t = ∅)
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  {r : B → RiemannSphere} (hr : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ r) (he : r ∘ p = pencilMap s t h)
  (d : finrank ℂ E = 2)

example :
    let hp := contMDiff_pencilMap s t h
    ∃! e : L.Iso (hyperplane.pullback hp),
      e.sectionsEquiv s = hyperplane.pullbackSections hp (linearForm 1 0) ∧
      e.sectionsEquiv t = hyperplane.pullbackSections hp (linearForm 0 1) :=
  existsUnique_pencilMap_iso s t h

example (b : B) {κ : Type*} (A : LineCocycle E M κ) :
    A.intersectionNumber d L = (TauCeti.RiemannSurface.degree r : ℤ) *
      A.intersectionNumber d ((line (point b)).pullback hp) :=
  intersectionNumber_pencil_factor s t h hp hr he d b A

example (hn : (canonicalLine E M).intersectionNumber d L < 0) (b : B) :
    (canonicalLine E M).intersectionNumber d ((line (point b)).pullback hp) < 0 :=
  intersectionNumber_pencil_factor_neg s t h hp hr he d hn b

variable [ConnectedSpace M] (hm : IsMinimalSurface E M) (ht : t ≠ 0)
  (hi : ∀ c : ℂ, s ≠ c • t) (hn : (canonicalLine E M).intersectionNumber d L < 0)

example : (2 : ℤ) ∣ (canonicalLine E M).intersectionNumber d L := by
  obtain ⟨_,_,_,_,_,_,_,_,_,u,_,_,_,_,_,he,_⟩ :=
    exists_rational_factor_of_negative_pencil s t h d hm hn ht hi
  exact ⟨-(TauCeti.RiemannSurface.degree u : ℤ),by rw [he]; ring⟩

end

section
open LineCocycle Function CurveDivisor
open scoped RiemannSphere
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [Nontrivial B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hs : Surjective p) (hc : ∀ b, IsConnected (p ⁻¹' {b}))
  (d : finrank ℂ E = 2) (b : B)
variable (hn : (canonicalLine E M).intersectionNumber d ((line (point b)).pullback hp) < 0)

example :
    (canonicalLine E M).intersectionNumber d ((line (point b)).pullback hp) = -2 ∧
      arithmeticGenus (fibreDivisorSection hp b) = 0 :=
  canonical_degree_of_negative_fibre hp hs hc d b hn

example (hz : arithmeticGenus (fibreDivisorSection hp b) = 0) :
    fibreMultiplicity hp hs b = 1 :=
  fibreMultiplicity_one_of_arithmeticGenus_zero hp hs b d hz

example (hm : IsRelativelyMinimal E p) : (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :=
  (regular_fibre_of_negative_degree hp hs hc d b hm hn).2.2.2.1

example (hm : IsRelativelyMinimal E p) :
    ∃ f : RiemannSphere → M, IsEmbeddedRationalCurve E f ∧
      range f = p ⁻¹' {b} ∧ HasNormalDegree E f 0 :=
  (regular_fibre_of_negative_degree hp hs hc d b hm hn).2.2.2.2

example (hm : IsMinimalSurface E M) (hn : ¬ (canonicalLine E M).IsNefOnCurves d) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M → B) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
        (hs : Surjective p), IsProperMap p ∧ (∀ b, IsConnected (p ⁻¹' {b})) ∧
        (∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) ∧
        ∀ b, (canonicalLine E M).intersectionNumber d ((line (point b)).pullback hp) = -2 ∧
          arithmeticGenus (fibreDivisorSection hp b) = 0 ∧
          fibreMultiplicity hp hs b = 1 ∧
          ∃ f : RiemannSphere → M, IsEmbeddedRationalCurve E f ∧
            range f = p ⁻¹' {b} ∧ HasNormalDegree E f 0) ∨
    (∃ (S : Set M) (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S ∧
      let H := C.reducedLine
      H.IsNefOnCurves d ∧ (canonicalLine E M).intersectionNumber d H < 0 ∧
      (0 < H.intersectionNumber d H ∧
      ∀ B : LineCocycle E M M, H.intersectionNumber d H *
        (canonicalLine E M).intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d H * H.intersectionNumber d B)) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  rational_fibres_or_proportional_curve_or_excess hm hn

end

section
open LineCocycle Function CurveDivisor
open scoped RiemannSphere
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}
  {d : finrank ℂ E = 2}
variable {ν : Type*} {F : LineCocycle E M ν} {u : F.sections}
  (h : (H.power (-1)).IsNefOnCurves d)
  (hc : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → H.intersectionNumber d C.reducedLine < 0 →
      ∀ B : LineCocycle E M M, H.intersectionNumber d B = 0 →
        C.reducedLine.intersectionNumber d B = 0)
  (hu : Dense {x | u.val x ≠ 0}) (hp : 0 < F.intersectionNumber d F)
  (hf : ∀ B : LineCocycle E M M, H.intersectionNumber d B = 0 →
      F.intersectionNumber d B = 0)
  (hh : 0 < H.intersectionNumber d H) (hm : IsMinimalSurface E M)
  (hn : ¬ (canonicalLine E M).IsNefOnCurves d)

example (ha : algebraicDimension E M = 2) (L : LineCocycle E M ι) :
    ∃ (A B : LineCocycle E M M) (s : A.sections) (t : B.sections),
      s ≠ 0 ∧ t ≠ 0 ∧ Nonempty (L.Iso (B.homLine A)) :=
  exists_effective_difference_of_algebraicDimension_two d ha L

example {s : L.sections} (hs : s ≠ 0) :
    ∃ (R : LineCocycle E M M) (r : R.sections), r ≠ 0 ∧
      H.intersectionNumber d R = 0 ∧
      ∀ B : LineCocycle E M M, H.intersectionNumber d B = 0 →
        R.intersectionNumber d B = L.intersectionNumber d B :=
  exists_orthogonal_residual h hc hs

example (L : LineCocycle E M ι) :
    ∃ (R : LineCocycle E M M) (r : R.sections), r ≠ 0 ∧
      H.intersectionNumber d R = 0 ∧
      ∀ B : LineCocycle E M M, H.intersectionNumber d B = 0 →
        (L.tensor R).intersectionNumber d B = 0 :=
  exists_effective_orthogonal_complement h hc hu hp hf L

example {s : L.sections} (hs : s ≠ 0) (ho : H.intersectionNumber d L = 0) :
    (∀ x, s.val x ≠ 0) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  nowhere_zero_of_orthogonal_or_excess h hc hu hp hf hh hs ho

example (L : LineCocycle E M ι) {κ : Type*} (B : LineCocycle E M κ) :
    H.intersectionNumber d H * L.intersectionNumber d B =
      H.intersectionNumber d L * H.intersectionNumber d B ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  rank_one_pairing_or_excess h hc hu hp hf hh L B

example :
    (∃ (A : LineCocycle E M M) (p q : A.sections),
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
        A.intersectionNumber d A = 0 ∧ (canonicalLine E M).intersectionNumber d A < 0) ∨
    (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  negative_pencil_or_rank_one_or_excess hm hn

example (he : (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))
    (A : LineCocycle E M ι) (B : LineCocycle E M μ) :
    canonicalSquare M d * A.intersectionNumber d B =
      (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B :=
  rank_one_pairing_of_centered he A B

example (hr : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    {s : L.sections} (hs : Dense {x | s.val x ≠ 0}) {x : M} (hx : s.val x = 0) :
    0 < L.intersectionNumber d L :=
  positive_square_of_rank_one hr hs hx

example (hr : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] [Nontrivial B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) :
    ¬ Surjective p :=
  not_surjective_to_curve_of_rank_one hr hp

example :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M → B) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
        (hs : Surjective p), IsProperMap p ∧ (∀ b, IsConnected (p ⁻¹' {b})) ∧
        (∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) ∧
        ∀ b, (canonicalLine E M).intersectionNumber d ((line (point b)).pullback hp) = -2 ∧
          arithmeticGenus (fibreDivisorSection hp b) = 0 ∧
          fibreMultiplicity hp hs b = 1 ∧
          ∃ f : RiemannSphere → M, IsEmbeddedRationalCurve E f ∧
            range f = p ⁻¹' {b} ∧ HasNormalDegree E f 0) ∨
    (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  rational_fibres_or_rank_one_or_excess hm hn

end

section
open Function Set LineCocycle
open scoped RiemannSphere
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
variable {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
variable {σ τ ρ : B → M}
  (hσ : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ σ) (hsσ : LeftInverse p σ)
  (hτ : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ τ) (hsτ : LeftInverse p τ)
  (hρ : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ ρ) (hsρ : LeftInverse p ρ)
variable [T2Space M] [T2Space B] [PreconnectedSpace M] [Nontrivial B]
  (hpr : IsProperMap p)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hf : ∀ b : B, ∃ i : RiemannSphere → M, IsEmbeddedRationalCurve E i ∧
    range i = p ⁻¹' {b})
  (h₀ : ∀ b, σ b ≠ τ b) (h₁ : ∀ b, σ b ≠ ρ b) (h₂ : ∀ b, τ b ≠ ρ b)
variable (e : E ≃ₗ[ℂ] ℂ × ℂ) {L K : LineCocycle E M M} {s : L.sections} {t : K.sections}

example [CompactSpace B] [ConnectedSpace B] {f : B → RiemannSphere}
    (h : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ f) (hdeg : (RiemannSphere.hyperplane.pullback h).degree = 1) :
    Bijective f ∧ IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ f :=
  ⟨RiemannSphere.bijective_of_degree_one h hdeg,
    RiemannSphere.isLocalDiffeomorph_of_degree_one h hdeg⟩

example : ∃ (L : LineCocycle E M M) (s : L.sections), IsDefiningSection s (range σ) :=
  exists_definingSection_of_section hp hσ hsσ e

example (hs : IsDefiningSection s (range σ)) {i : RiemannSphere → M}
    (hi : IsEmbeddedRationalCurve E i) {b : B} (hr : range i = p ⁻¹' {b}) :
    (L.pullback hi.holomorphic).degree = 1 :=
  hs.degree_pullback_fibre hp hσ hsσ (e.finrank_eq.trans (by simp [finrank_prod]))
    hi.holomorphic hi.embedding.injective hi.immersion hr

example (hs : IsDefiningSection s (range σ)) (ht : IsDefiningSection t (range τ)) :
    Nonempty (L.Iso K) :=
  iso_of_rational_section_divisors hp hσ hsσ hτ hsτ hρ hsρ hpr hd hf e hs ht h₁ h₂

example :
    ∃ q : M → RiemannSphere, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q ∧
      (∀ b, q (σ b) = ↑(0 : ℂ)) ∧ (∀ b, q (τ b) = RiemannSphere.infinity) ∧
      ∀ (b : B) (i : RiemannSphere → M), IsEmbeddedRationalCurve E i →
        range i = p ⁻¹' {b} → Bijective (q ∘ i) ∧
        ∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ) (q ∘ i) x) :=
  exists_fibrePencil_of_three_sections hp hσ hsσ hτ hsτ hρ hsρ hpr hd hf h₀ h₁ h₂ e

example :
    ∃ d : Diffeomorph 𝓘(ℂ,E) (𝓘(ℂ).prod 𝓘(ℂ)) M (B × RiemannSphere) ∞,
      (∀ x, (d x).1 = p x) ∧
      (∀ b, d (σ b) = (b,↑(0 : ℂ))) ∧ (∀ b, d (τ b) = (b,RiemannSphere.infinity)) :=
  exists_rational_product_of_three_sections hp hσ hsσ hτ hsτ hρ hsρ hpr hd hf h₀ h₁ h₂ e

end

section
open Function Set LineCocycle TopologicalSpace
open scoped RiemannSphere
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
variable {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
variable [T2Space M] [T2Space B]
  (hpr : IsProperMap p)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hf : ∀ b : B, ∃ i : RiemannSphere → M, IsEmbeddedRationalCurve E i ∧
    range i = p ⁻¹' {b})
variable (d : finrank ℂ E = 2)

example (e : E ≃ₗ[ℂ] ℂ × ℂ) {ι : Type} [Finite ι] {b : B} {x : ι → M}
    (hx : Injective x) (hb : ∀ i, p (x i) = b) :
    ∃ (U : Opens B) (h : b ∈ U), IsConnected (U : Set B) ∧
      ∃ g : ι → U → fibreTube hp.continuous U,
        (∀ i, ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ (g i)) ∧
        (∀ i, LeftInverse (tubeProjection hp.continuous U) (g i)) ∧
        (∀ i, (g i ⟨b,h⟩).val = x i) ∧ ∀ z, Injective (fun i ↦ g i z) :=
  exists_disjoint_sections_of_regular_points hp e hx hb (fun i ↦ hd (x i))

example (U : Opens B) :
    ∀ b : U, ∃ j : RiemannSphere → fibreTube hp.continuous U,
      IsEmbeddedRationalCurve E j ∧ range j = tubeProjection hp.continuous U ⁻¹' {b} :=
  rational_fibres_tubeProjection hp hf U

example (e : E ≃ₗ[ℂ] ℂ × ℂ) (b : B) :
    ∃ U : Opens B, b ∈ U ∧ IsConnected (U : Set B) ∧
      ∃ d : Diffeomorph 𝓘(ℂ,E) (𝓘(ℂ).prod 𝓘(ℂ)) (fibreTube hp.continuous U)
          (U × RiemannSphere) ∞,
        ∀ x, (d x).1 = tubeProjection hp.continuous U x :=
  exists_rational_fibreTube_product hp hpr hd hf e b

example : IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p :=
  isHolomorphicFibreBundle_of_rational_fibres hp hpr hd hf d

example :
    IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p ↔
      (∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) ∧
      ∀ b : B, ∃ i : RiemannSphere → M, IsEmbeddedRationalCurve E i ∧
        range i = p ⁻¹' {b} :=
  isHolomorphicFibreBundle_sphere_iff hp hpr d

example [CompactSpace M] [ConnectedSpace M] (hm : IsMinimalSurface E M)
    (hn : ¬ (canonicalLine E M).IsNefOnCurves d) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M → B), IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p) ∨
    (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  rational_bundle_or_rank_one_or_excess hm hn

end

section
open Function Set LineCocycle RiemannSphere
variable {a b c d u v w t : ℂ} (h : a * d - b * c ≠ 0) (k : u * t - v * w ≠ 0)

example (s : hyperplane.sections) :
    s = linearForm (s.val infinity) (s.val ↑(0 : ℂ)) :=
  eq_linearForm s

example : Bijective (fractionalLinear a b c d h) ∧
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ (fractionalLinear a b c d h) :=
  fractionalLinear_biholomorphic h

example (f : RiemannSphere ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ RiemannSphere) :
    ∃ (a b c d : ℂ) (h : a * d - b * c ≠ 0), (f : RiemannSphere → RiemannSphere) =
      fractionalLinear a b c d h :=
  exists_fractionalLinear f

example (f : RiemannSphere ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ RiemannSphere) {x y : ℂ}
    (hi : HasHomogeneousCoordinates (f infinity) a c)
    (hz : HasHomogeneousCoordinates (f ↑(0 : ℂ)) b d)
    (ho : HasHomogeneousCoordinates (f ↑(1 : ℂ)) x y) :
    let r := x * d - b * y
    let s := a * y - x * c
    ∃ h : (r*a) * (s*d) - (s*b) * (r*c) ≠ 0,
      (f : RiemannSphere → RiemannSphere) = fractionalLinear (r*a) (s*b) (r*c) (s*d) h :=
  fractionalLinear_of_three_points f hi hz ho

example :
    ∃ l : (a*u+b*w)*(c*v+d*t)-(a*v+b*t)*(c*u+d*w) ≠ 0,
      fractionalLinear a b c d h ∘ fractionalLinear u v w t k =
        fractionalLinear (a*u+b*w) (a*v+b*t) (c*u+d*w) (c*v+d*t) l :=
  fractionalLinear_comp h k

example :
    fractionalLinear u v w t k = fractionalLinear a b c d h ↔
      ∃ r : ℂ, r ≠ 0 ∧ u = r*a ∧ v = r*b ∧ w = r*c ∧ t = r*d :=
  fractionalLinear_eq_iff h k

end

section
open Function Set RiemannSphere
variable {E D M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace D B]
  {p : M → B} {U U' : Set B} {b₀ : B}
variable (s : HolomorphicBundleChart E D ℂ RiemannSphere p U)
  (t : HolomorphicBundleChart E D ℂ RiemannSphere p U')

example {f : B → RiemannSphere → RiemannSphere}
    (hf : ∀ t ∈ U, ∃ e : RiemannSphere ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ RiemannSphere, f t = e)
    (hi : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ (fun t ↦ f t infinity) U)
    (hz : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ (fun t ↦ f t ↑(0 : ℂ)) U)
    (h₁ : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ (fun t ↦ f t ↑(1 : ℂ)) U)
    (ho : IsOpen U) (hb₀ : b₀ ∈ U) :
    ∃ V : Set B, IsOpen V ∧ b₀ ∈ V ∧ V ⊆ U ∧
      ∃ a b c d : B → ℂ, ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ a V ∧
        ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ b V ∧ ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ c V ∧
        ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ d V ∧
        ∀ t ∈ V, ∃ h : a t * d t - b t * c t ≠ 0,
          f t = fractionalLinear (a t) (b t) (c t) (d t) h :=
  exists_local_fractionalLinear hf hi hz h₁ ho hb₀

example {a b c d u v w t : B → ℂ}
    (ha : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ a U) (hb : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ b U)
    (hc : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ c U) (hd : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ d U)
    (hu : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ u U) (hv : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ v U)
    (he : ∀ x ∈ U, ∃ (h : a x * d x - b x * c x ≠ 0) (k : u x * t x - v x * w x ≠ 0),
      fractionalLinear (u x) (v x) (w x) (t x) k =
        fractionalLinear (a x) (b x) (c x) (d x) h) :
    ∃ r : B → ℂ, ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ r U ∧
      ∀ x ∈ U, r x ≠ 0 ∧ u x = r x*a x ∧ v x = r x*b x ∧
        w x = r x*c x ∧ t x = r x*d x :=
  exists_scale_of_fractionalLinear_eq ha hb hc hd hu hv he

example (hb₀ : b₀ ∈ U ∩ U') :
    ∃ V : Set B, IsOpen V ∧ b₀ ∈ V ∧ V ⊆ U ∩ U' ∧
      ∃ a b c d : B → ℂ, ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ a V ∧
        ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ b V ∧ ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ c V ∧
        ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ d V ∧
        ∀ x ∈ V, ∃ h : a x * d x - b x * c x ≠ 0,
          s.change t x = fractionalLinear (a x) (b x) (c x) (d x) h :=
  s.exists_fractionalLinear_change t hb₀

end

section
open LineCocycle Function
variable {G : Type*} [AddCommGroup G] [Module ℤ G] [Module.Finite ℤ G]
  {B : LinearMap.BilinForm ℤ G} (hs : B.IsSymm) (hu : Surjective B)
  {k : G} (hk : 0 < B k k)
  (hp : ∀ x y, B k k * B x y = B k x * B k y)

example : finrank ℤ G = 1 :=
  finrank_eq_one_of_pairing hs hu hk hp

example : ∃ x : G, B x x = 1 :=
  exists_square_one_of_pairing hs hu hk hp

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable (ha : algebraicDimension E M = 2)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))

example : ((canonicalLine E M).power (-1)).IsNefOnCurves d :=
  anticanonical_isNefOnCurves_of_rank_one h

example (h₂ : Subsingleton (holomorphicCohomology E M 2)) :
    Surjective (fun A : LineCocycle E M M ↦ surfaceIntegralDuality M d A.firstChern) :=
  surjective_surfaceIntegralDuality_firstChern d h₂

example (h₂ : Subsingleton (holomorphicCohomology E M 2)) :
    bettiNumber M 2 = 1 ∧ ∃ H : LineCocycle E M M, H.intersectionNumber d H = 1 :=
  bettiNumber_two_and_square_one h₂ h.1 h.2.2

example (h₂ : Subsingleton (holomorphicCohomology E M 2)) :
    bettiNumber M 2 = 1 ∧ ∃ H : LineCocycle E M M, H.intersectionNumber d H = 1 ∧
      (canonicalLine E M).intersectionNumber d H < 0 :=
  exists_square_one_negative_of_rank_one h h₂

example {ι : Type*} {H : LineCocycle E M ι} (hs : H.intersectionNumber d H = 1) :
    Odd (-(canonicalLine E M).intersectionNumber d H) :=
  odd_canonical_degree_of_square_one ha hs

example :
    (bettiNumber M 2 = 1 ∧ Subsingleton (holomorphicCohomology E M 2) ∧
      ∃ (H : LineCocycle E M M) (r : ℤ), 0 < r ∧ Odd r ∧ H.intersectionNumber d H = 1 ∧
        (canonicalLine E M).intersectionNumber d H = -r ∧ canonicalSquare M d = r^2 ∧
        (∀ A : LineCocycle E M M, (canonicalLine E M).intersectionNumber d A =
          -r * H.intersectionNumber d A) ∧
        ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
          IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  rank_one_generator_or_excess ha h

example :
    (bettiNumber M 2 = 1 ∧ 0 < canonicalSquare M d ∧ canonicalSquare M d % 8 = 1) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  rank_one_congruence_or_excess ha h

end

section
open Function LineCocycle
open scoped RiemannSphere

example {M Y : Type*} {p : Y → M} {S : Set M} (h : S.Finite)
    {n : ℕ} (hn : 0 < n) (hc : ∀ x, Nat.card {y : Y // p y = x} = n)
    (hf : (p ⁻¹' S).Finite) (f : M → ℤ) :
    ∑ y ∈ hf.toFinset, f (p y) = (n : ℤ) * ∑ x ∈ h.toFinset, f x :=
  sum_preimage_of_card_fibre h hn hc hf f

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {p : Y → M}

example (h₂ : Subsingleton (holomorphicCohomology E M 2))
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p) {κ : Type*} (P : LineCocycle E Y κ) :
    ∃ A : LineCocycle E M M, ∀ (I : Type*) (L : LineCocycle E M I),
      (L.pullback hp).intersectionNumber d P = L.intersectionNumber d A :=
  exists_intersectionNumber_pushforward d h₂ hp P

example (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p)
    {n : ℕ} (hn : 0 < n) (hc : ∀ x, Nat.card {y : Y // p y = x} = n)
    {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ}
    {s : L.sections} {t : K.sections}
    (hs : Dense {x | s.val x ≠ 0}) (hf : (commonZeros s t).Finite) :
    (L.pullback hp.contMDiff).intersectionNumber d (K.pullback hp.contMDiff) =
      (n : ℤ) * L.intersectionNumber d K :=
  intersectionNumber_pullback_of_finite_commonZeros d hp hn hc hs hf

example (h₂ : Subsingleton (holomorphicCohomology E M 2))
    (he : ∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p) {ι : Type} (A : LineCocycle E M ι)
    {κ : Type*} (P : LineCocycle E Y κ) :
    canonicalSquare M d * (A.pullback hp).intersectionNumber d P =
      (canonicalLine E M).intersectionNumber d A *
        ((canonicalLine E M).pullback hp).intersectionNumber d P :=
  intersectionNumber_pullback_rank_one h₂ he hp A P

example (ha : algebraicDimension E M = 2)
    (h₂ : Subsingleton (holomorphicCohomology E M 2)) (h : 0 < canonicalSquare M d)
    (he : ∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)
    (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p)
    {n : ℕ} (hn : 0 < n) (hc : ∀ x, Nat.card {y : Y // p y = x} = n) :
    canonicalSquare Y d = n * canonicalSquare M d :=
  canonicalSquare_cover_of_rank_one ha h₂ h he hp hn hc

example (m : MinimalModel E M) (he : canonicalSquare M d % 8 = 2)
    (he' : canonicalSquare m.Space d % 8 = 1) :
    m.steps % 8 = 7 :=
  m.steps_mod_of_canonicalSquare he he'

example (m : MinimalModel E M)
    (ha : algebraicDimension E M = 2) (hk : kodairaDimension E M = ⊥)
    (h : 0 < canonicalSquare M d) (he : canonicalSquare M d % 8 = 2)
    (hb : (bettiNumber M 2).toNat < 8) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : m.Space → B), IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p) ∨
      ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) :=
  m.rational_bundle_of_congruence_or_excess ha hk h he hb

example (ha : algebraicDimension E M = 2) (hk : kodairaDimension E M = ⊥)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p)
    (hc : ∀ x, Nat.card {y : Y // p y = x} = 2)
    (hb : (bettiNumber Y 2).toNat < 8) (m : MinimalModel E Y) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : m.Space → B), IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p) ∨
    (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) :=
  rational_bundle_of_double_cover_or_excess ha hk h hp hc hb m

end

section
open LineCocycle
open scoped RiemannSphere ENat

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {p : Y → M}

example (d : finrank ℂ E = 2) (hp : IsCoveringMap p)
    {n : ℕ} (hn : 0 < n) (hc : ∀ x, Nat.card {y : Y // p y = x} = n) :
    (2 - 2 * ((firstBettiNumber Y).toNat : ℤ) + (bettiNumber Y 2).toNat) =
      n * (2 - 2 * ((firstBettiNumber M).toNat : ℤ) + (bettiNumber M 2).toNat) :=
  bettiNumbers_of_finite_surface_cover d hp hn hc

example (d : finrank ℂ E = 2)
    (hp : IsCoveringMap p) (hc : ∀ x, Nat.card {y : Y // p y = x} = 2) (hb : bettiNumber M 2 = 1)
    (hq : ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ≤ firstBettiNumber M + 1)
    (he : (finrank ℂ (holomorphicCohomology E Y 1) : ℤ) - 1 =
      2 * (finrank ℂ (holomorphicCohomology E M 1) - 1 : ℤ)) :
    (bettiNumber Y 2).toNat ≤ 4 :=
  secondBetti_bound_of_double_irregularity d hp hc hb hq he

variable {ι : Type*} {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}

example (h : L.IsTorsion) (d : finrank ℂ E = 2)
    (ha : algebraicDimension E M = 2) (i : ℤ) :
    ((finrank ℂ (L.power i).sections : ℤ) - finrank ℂ ((L.power i).cohomology 1) +
      finrank ℂ ((L.power i).cohomology 2)) =
      (1 - (finrank ℂ (holomorphicCohomology E M 1) : ℤ) +
      finrank ℂ (holomorphicCohomology E M 2)) :=
  h.three_terms_power d ha i

example {κ : Type*} {P : LineCocycle E M κ}
    (hp : P.IsNefOnCurves d) (hk : (canonicalLine E M).intersectionNumber d P < 0) :
    finrank ℂ (holomorphicCohomology E (L.Root s hn hs) 2) = 0 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  Root.second_vanishes_or_excess hp hk

example [ConnectedSpace (L.Root s hn hs)] (d : finrank ℂ E = 2) (ha : algebraicDimension E M = 2) :
    (1 - (finrank ℂ (holomorphicCohomology E (L.Root s hn hs) 1) : ℤ) +
      finrank ℂ (holomorphicCohomology E (L.Root s hn hs) 2)) =
      n * (1 - (finrank ℂ (holomorphicCohomology E M 1) : ℤ) +
      finrank ℂ (holomorphicCohomology E M 2)) :=
  Root.three_terms_eq_mul d ha

example [ConnectedSpace (L.Root s hn hs)] (ha : algebraicDimension E M = 2)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))) :
    (finrank ℂ (holomorphicCohomology E (L.Root s hn hs) 1) : ℤ) - 1 =
      n * (finrank ℂ (holomorphicCohomology E M 1) - 1 : ℤ) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  Root.irregularity_of_rank_one_or_excess ha h

example (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))) :
    kodairaDimension E M = ⊥ :=
  kodairaDimension_eq_bot_of_rank_one h

end

section
open LineCocycle
open scoped RiemannSphere ENat

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {L : LineCocycle E M ι}
  {s : (L.power (2 : ℕ)).sections} {hn : 0 < (2 : ℕ)} {hs : ∀ x, s.val x ≠ 0}
variable [ConnectedSpace (L.Root s hn hs)]

example (ha : algebraicDimension E M = 2)
    (hq : ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ≤ firstBettiNumber M + 1)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))) :
    (bettiNumber (L.Root s hn hs) 2).toNat ≤ 4 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  Root.secondBetti_le_four_of_rank_one_or_excess ha hq h

example (ha : algebraicDimension E M = 2)
    (hq : ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ≤ firstBettiNumber M + 1)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    (m : MinimalModel E (L.Root s hn hs)) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : m.Space → B), IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p) ∨
    (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) :=
  Root.rational_bundle_of_rank_one_or_excess ha hq h m

end

section
open Function LineCocycle

example {X B : Type} [TopologicalSpace X] [TopologicalSpace B] [PathConnectedSpace B]
    {p : C(X,B)} (h : HasLocalProducts p) (b : B)
    [PathConnectedSpace ↥(p ⁻¹' {b})] [Subsingleton (FirstHomology ↥(p ⁻¹' {b}))] :
    Bijective (FirstHomology.map p) :=
  h.bijective_firstHomology b

section
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [ConnectedSpace B] {p : M → B}

example (h : IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p) :
    firstBettiNumber M = firstBettiNumber B :=
  h.firstBettiNumber_eq_of_sphere

example [CompactSpace B] (hb : 0 < firstBettiNumber B)
    {g : RiemannSphere → B} (hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g) (z w : RiemannSphere) :
    g z = g w :=
  eq_of_sphere_map_of_firstBettiNumber_pos hb hg z w

end

section
open scoped RiemannSphere

variable {E F : Type*} {M Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace F M] [TopologicalSpace Y] [ChartedSpace E Y]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ Y] {p : Y → M} [PreconnectedSpace Y]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [ConnectedSpace B] [CompactSpace B]

example {S T : Set Y} (h : IsAnalyticHypersurface E S) (k : IsAnalyticHypersurface E T) :
    IsAnalyticHypersurface E (S ∪ T) :=
  h.union k

example {S : Set Y} (h : IsAnalyticHypersurface E S)
    (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p) (hs : Surjective p)
    {σ : Y → Y} (hσ : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ σ)
    (hpair : ∀ x y, p x = p y ↔ x = y ∨ σ x = y) :
    IsAnalyticHypersurface F (p '' S) :=
  h.image_of_pair hp hs hσ hpair

example (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p) (hs : Surjective p)
    {σ : Y → Y} (hσ : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ σ)
    (hpair : ∀ x y, p x = p y ↔ x = y ∨ σ x = y)
    (hb : 0 < firstBettiNumber B) {f : Y → B} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f) (hu : Surjective f)
    {b : B} {i : RiemannSphere → Y} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)
    (he : range i = f ⁻¹' {b}) :
    ∃ S T : Set M, IsAnalyticHypersurface F S ∧ IsAnalyticHypersurface F T ∧
      S.Nonempty ∧ T.Nonempty ∧ Disjoint S T :=
  exists_disjoint_hypersurfaces_of_pair hp hs hσ hpair hb hf hu hi he

end

section
open scoped RiemannSphere

variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [TopologicalSpace Z] [ChartedSpace E Z] [T2Space Z]
  {π : Y → Z}
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]

example (hπ : IsModificationOffFinite E π) {f : Z → B}
    (hf : IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere f) :
    ∃ A : Set B, A.Finite ∧ ∀ b ∉ A,
      ∃ i : RiemannSphere → Y, ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i ∧
      range i = (f ∘ π) ⁻¹' {b} :=
  hπ.exists_rational_fibres hf

end

section
open scoped RiemannSphere ENat

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {p : Y → M}

example (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    {S T : Set M}
    (hS : IsAnalyticHypersurface E S) (hT : IsAnalyticHypersurface E T)
    (hs : S.Nonempty) (ht : T.Nonempty) :
    (S ∩ T).Nonempty :=
  inter_nonempty_of_rank_one h hS hT hs ht

example (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p) (hs : Surjective p)
    {σ : Y → Y} (hσ : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ σ)
    (hpair : ∀ x y, p x = p y ↔ x = y ∨ σ x = y)
    (m : MinimalModel E Y)
    {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] [CompactSpace B] [ConnectedSpace B]
    {f : m.Space → B} (hf : IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere f) :
    firstBettiNumber M = 0 :=
  firstBettiNumber_eq_zero_of_ruled_pair_of_rank_one h hp hs hσ hpair m hf

example (ha : algebraicDimension E M = 2)
    (hq : ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ≤ firstBettiNumber M + 1)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))) :
    firstBettiNumber M = 0 ∨
    (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E M M) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) :=
  firstBettiNumber_eq_zero_of_rank_one_or_excess ha hq h

example (ha : algebraicDimension E M = 2)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))) :
    (firstBettiNumber M = 0 ∧ bettiNumber M 2 = 1 ∧
      finrank ℂ (holomorphicCohomology E M 1) = 0 ∧
      Subsingleton (holomorphicCohomology E M 2) ∧
      kodairaDimension E M = ⊥) ∨
    firstBettiNumber M + 1 < ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ∨
    (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E M M) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) :=
  rank_one_invariants_or_obstruction ha h

end

section
variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {L : LineCocycle E M ι} {s : (L.power (2 : ℕ)).sections}
  {hn : 0 < (2 : ℕ)} {hs : ∀ x, s.val x ≠ 0}

example : ∃ σ : L.Root s hn hs → L.Root s hn hs, IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ σ ∧
      Involutive σ ∧ (∀ x, σ x ≠ x) ∧ ∀ x y, x.base = y.base ↔ x = y ∨ σ x = y :=
  Root.exists_pair_involution

end

end

section
open LineCocycle Function
open scoped RiemannSphere ENat
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}

example (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    {s : L.sections} (hs : Dense {x | s.val x ≠ 0}) (hd : H.intersectionNumber d L = 1) :
    L.IsReducedSection s {x | s.val x = 0} ∧
      IsIrreducibleAnalyticSubset E {x | s.val x = 0} :=
  reduced_irreducible_of_degree_one hp hs hd

example {s : L.sections} (hr : L.IsReducedSection s {x | s.val x = 0})
    (hi : IsIrreducibleAnalyticSubset E {x | s.val x = 0})
    (hd : H.intersectionNumber d L = 1) :
    finrank ℂ (moduleCohomology (divisorModule s H) 0) ≤ 2 ∧
      (1 < finrank ℂ (moduleCohomology (divisorModule s H) 0) → arithmeticGenus s = 0) :=
  hr.finrank_of_irreducible_degree_one hi hd

variable (ha : algebraicDimension E M = 2) (hq : finrank ℂ (holomorphicCohomology E M 1) = 0)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    (hu : H.intersectionNumber d H = 1) (hk : (canonicalLine E M).intersectionNumber d H < 0)

example {κ : Type*} (L : LineCocycle E M ι) (A : LineCocycle E M κ) :
    L.intersectionNumber d A =
      H.intersectionNumber d L * H.intersectionNumber d A :=
  intersectionNumber_eq_product_of_square_one hu h L A

example (hl : 0 ≤ H.intersectionNumber d L) :
    2 + H.intersectionNumber d L *
        (H.intersectionNumber d L - (canonicalLine E M).intersectionNumber d H) ≤
      2 * (finrank ℂ L.sections : ℤ) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  section_bound_of_rank_one_or_excess ha hq h hu hk hl

example (hl : H.intersectionNumber d L = 0) :
    L.IsTrivial ∨ ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  isTrivial_of_rank_one_degree_zero_or_excess ha hq h hu hk hl

example : Nonempty (L.Iso (H.power (H.intersectionNumber d L))) ∨ ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  iso_power_of_rank_one_or_excess ha hq h hu hk L

example : Bijective (fun n : ℤ ↦ H.picardClass ^ n) ∨ ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  picard_bijective_of_rank_one_or_excess ha hq h hu hk

example {s : H.sections} (hs : s ≠ 0) :
    H.IsReducedSection s {x | s.val x = 0} ∧
      IsIrreducibleAnalyticSubset E {x | s.val x = 0} ∧
      0 ≤ arithmeticGenus s ∧
      2 * arithmeticGenus s = 3 + (canonicalLine E M).intersectionNumber d H :=
  member_of_square_one_of_rank_one h hu hk hs

example {s : H.sections} (hs : s ≠ 0) :
    finrank ℂ H.sections ≤ 3 ∧
      (2 < finrank ℂ H.sections → arithmeticGenus s = 0) :=
  finrank_le_three_of_square_one h hu hk hs

example :
    (((canonicalLine E M).intersectionNumber d H = -1 ∧
        finrank ℂ H.sections = 2 ∧ ∀ s : H.sections, s ≠ 0 → arithmeticGenus s = 1) ∨
      ((canonicalLine E M).intersectionNumber d H = -3 ∧
        finrank ℂ H.sections = 3 ∧ ∀ s : H.sections, s ≠ 0 →
          ∃ i : RiemannSphere → M, IsEmbeddedRationalCurve E i ∧ range i = {x | s.val x = 0})) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  generator_cases_of_rank_one_or_excess h hu hk ha hq

example :
    ((firstBettiNumber M = 0 ∧ bettiNumber M 2 = 1 ∧
      finrank ℂ (holomorphicCohomology E M 1) = 0 ∧
      Subsingleton (holomorphicCohomology E M 2) ∧
      kodairaDimension E M = ⊥) ∧
      ∃ H : LineCocycle E M M, H.intersectionNumber d H = 1 ∧
        (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine) ∧
        Bijective (fun n : ℤ ↦ H.picardClass ^ n) ∧
        Nonempty ((canonicalLine E M).Iso
      (H.power ((canonicalLine E M).intersectionNumber d H))) ∧
        (((canonicalLine E M).intersectionNumber d H = -1 ∧
        finrank ℂ H.sections = 2 ∧ ∀ s : H.sections, s ≠ 0 → arithmeticGenus s = 1) ∨
          ((canonicalLine E M).intersectionNumber d H = -3 ∧
        finrank ℂ H.sections = 3 ∧ ∀ s : H.sections, s ≠ 0 →
          ∃ i : RiemannSphere → M, IsEmbeddedRationalCurve E i ∧ range i = {x | s.val x = 0}))) ∨
    firstBettiNumber M + 1 < ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ∨
    (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E M M) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) :=
  rank_one_generator_cases_or_obstruction ha h

end

section
open LineCocycle Function
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
variable (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)

example (hd : DividesSection s t) : ∃ c : ℂ, t = c • s :=
  hd.exists_smul_of_compact

example (hs : s ≠ 0) (ht : ∀ c : ℂ, t ≠ c • s) :
    ∃ x, commonZeros s t = {x} ∧
      Injective ((sectionDifferential s x).prod (sectionDifferential t x)) :=
  exists_unique_transverse_of_degree_one hu hp hs ht

example {x : M} (hx : s.val x ≠ 0) (v : E) :
    sectionDifferential (t - (t.val x / s.val x) • s) x v =
      s.val x * modelDifferential E ℂ (fun y ↦ t.val y / s.val y) x v :=
  sectionDifferential_centered_ratio t s hx v

example (hs : s ≠ 0) (ht : ∀ c : ℂ, t ≠ c • s) {x : M}
    (hxs : s.val x = 0) (hxt : t.val x = 0)
    {u : H.sections} (hxu : u.val x = 0) :
    ∃ a b : ℂ, u = a • s + b • t :=
  exists_linear_combination_of_common_zero hu hp hs ht hxs hxt hxu

example (h : finrank ℂ H.sections = 2) :
    ∃! x : M, ∀ s : H.sections, s.val x = 0 :=
  existsUnique_basePoint_of_finrank_two hu hp h

example (h : finrank ℂ H.sections = 3) :
    ∀ x : M, ∃ s : H.sections, s.val x ≠ 0 :=
  basePointFree_of_finrank_three hu hp h

variable (b : Basis (Fin 3) ℂ H.sections) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)

example (x : M) : (fun j ↦ (b j).val x) ≠ 0 :=
  basis_values_ne_zero hu hp b x

example (a z : ℂ) :
    ∃! x : M, (b j).val x = a * (b i).val x ∧ (b k).val x = z * (b i).val x :=
  existsUnique_affine_equations hu hp b hij hik hjk a z

example {x : M} (hx : (b i).val x ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞
      (fun y ↦ ((b j).val y / (b i).val y,(b k).val y / (b i).val y)) x :=
  isLocalDiffeomorphAt_section_ratios hu hp b hij hik hjk hx

end

section
open Projectivization ProjectivePlane
open scoped ProjectivePlane
variable (i j : Fin 3) (v w : Fin 3 → ℂ) (hv : v ≠ 0) (hw : w ≠ 0)
  (z : ℂ × ℂ) (p : ProjectivePlane)

example : mk ℂ v hv = mk ℂ w hw ↔ ∀ k l, v k * w l = v l * w k :=
  mk_eq_iff_cross v hv w hw

example : mk ℂ v hv ∈ (affine i).source ↔ v i ≠ 0 :=
  mem_affine_source i v hv

example : affine i (mk ℂ v hv) = (v (i.succAbove 0) / v i,v (i.succAbove 1) / v i) :=
  affine_mk i v hv

example : affine j ((affine i).symm z) = ratios j (normalized i z) :=
  affine_change i j z

example (h : p ∈ (affine i).source) :
    IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ (affine i) p :=
  isLocalDiffeomorphAt_affine i h

example : IsLocalDiffeomorph 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ (affine i).symm :=
  isLocalDiffeomorph_affine_symm i

example : IsCompactComplexSurface (ℂ × ℂ) ProjectivePlane :=
  ProjectivePlane.surface

example : IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ ProjectivePlane := inferInstance

end

section
open Function LineCocycle ProjectivePlane
open scoped ENat RiemannSphere ProjectivePlane

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι}

variable (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (b : Basis (Fin 3) ℂ H.sections)


example (i : Fin 3) : BijOn (fun x ↦ ProjectivePlane.ratios i (fun j ↦ (b j).val x))
      {x | (b i).val x ≠ 0} univ :=
  bijOn_sectionRatios hu hp b i

example : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ (threeSectionMap b (basis_values_ne_zero hu hp b)) :=
  contMDiff_threeSectionMap b (basis_values_ne_zero hu hp b)

example : Bijective (threeSectionMap b (basis_values_ne_zero hu hp b)) :=
  bijective_threeSectionMap hu hp b

example : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ (threeSectionMap b (basis_values_ne_zero hu hp b)) :=
  isLocalDiffeomorph_threeSectionMap hu hp b

example : M ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane :=
  planeEquiv hu hp b

example (i : Fin 3) (z : ℂ × ℂ) :
    let x := (planeEquiv hu hp b).symm ((affine i).symm z)
    (b i).val x ≠ 0 ∧ ratios i (fun j ↦ (b j).val x) = z :=
  planeEquiv_symm_affine hu hp b i z

example (h : finrank ℂ H.sections = 3) :
    Nonempty (M ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) :=
  nonempty_planeEquiv_of_square_one hu hp h

example (ha : algebraicDimension E M = 2)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))) :
    Nonempty (M ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) ∨
    ((firstBettiNumber M = 0 ∧ bettiNumber M 2 = 1 ∧
      finrank ℂ (holomorphicCohomology E M 1) = 0 ∧
      Subsingleton (holomorphicCohomology E M 2) ∧
      kodairaDimension E M = ⊥) ∧
      ∃ H : LineCocycle E M M, H.intersectionNumber d H = 1 ∧
        (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine) ∧
        Bijective (fun n : ℤ ↦ H.picardClass ^ n) ∧
        Nonempty ((canonicalLine E M).Iso (H.power (-1))) ∧
        (canonicalLine E M).intersectionNumber d H = -1 ∧
        finrank ℂ H.sections = 2 ∧
        (∀ s : H.sections, s ≠ 0 → arithmeticGenus s = 1) ∧
        (∃! x : M, ∀ s : H.sections, s.val x = 0)) ∨
    firstBettiNumber M + 1 < ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ∨
    (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E M M) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) :=
  plane_or_anticanonical_pencil_of_rank_one ha h

example (hm : IsMinimalSurface E M)
    (hn : ¬ (canonicalLine E M).IsNefOnCurves d) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M → B), IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p) ∨
    Nonempty (M ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) ∨
    ((0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)) ∧
      (firstBettiNumber M = 0 ∧ bettiNumber M 2 = 1 ∧
      finrank ℂ (holomorphicCohomology E M 1) = 0 ∧
      Subsingleton (holomorphicCohomology E M 2) ∧
      kodairaDimension E M = ⊥) ∧
      ∃ H : LineCocycle E M M, H.intersectionNumber d H = 1 ∧
        (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine) ∧
        Bijective (fun n : ℤ ↦ H.picardClass ^ n) ∧
        Nonempty ((canonicalLine E M).Iso (H.power (-1))) ∧
        (canonicalLine E M).intersectionNumber d H = -1 ∧
        finrank ℂ H.sections = 2 ∧
        (∀ s : H.sections, s ≠ 0 → arithmeticGenus s = 1) ∧
        (∃! x : M, ∀ s : H.sections, s.val x = 0)) ∨
    firstBettiNumber M + 1 < ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ∨
    (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E M M) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) :=
  rational_bundle_or_plane_or_pencil hm hn

end

section
open LineCocycle PointBlowup
open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  (e : E ≃L[ℂ] ℂ × ℂ)
variable (hu : H.intersectionNumber (finrank_eq_two e) H = 1)
    (hk : (canonicalLine E M).intersectionNumber (finrank_eq_two e) H = -1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber (finrank_eq_two e) C.reducedLine)
    (h₂ : finrank ℂ H.sections = 2)

example (a : M) (hz : commonZeros s t = {a})
    (hi : Function.Injective ((sectionDifferential s a).prod (sectionDifferential t a))) :
    H.multiplicityAt s a = 1 ∧ H.multiplicityAt t a = 1 :=
  multiplicities_of_simple_basePoint e a hz hi

example (a : M) (hz : commonZeros s t = {a})
    (hi : Function.Injective ((sectionDifferential s a).prod (sectionDifferential t a))) :
    ∃ u v : (transformLine e a H 1).sections, commonZeros u v = ∅ ∧
      (∀ x, u.val x * (exceptionalSection e a).val x = s.val (blowdown e a x)) ∧
      (∀ x, v.val x * (exceptionalSection e a).val x = t.val (blowdown e a x)) :=
  exists_free_transform_of_simple_basePoint e a hu hz hi

example (a : M) (hr : H.IsReducedSection s {x | s.val x = 0})
    (hi : IsIrreducibleAnalyticSubset E {x | s.val x = 0}) :
    IsIrreducibleAnalyticSubset E (strictTransformSet e a {x | s.val x = 0}) :=
  irreducible_strictTransformSet e a hr hi

example :
    ∃ (a : M) (s t : H.sections) (D : PencilResolution e a s t),
      s ≠ 0 ∧ (∀ c : ℂ, t ≠ c • s) ∧ commonZeros s t = {a} ∧
      IsEllipticFibration E D.projection ∧
      (∃ j : RiemannSphere → PointBlowup e a, ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j ∧
      D.projection ∘ j = id ∧ range j = range (exceptional e a)) ∧
      ∀ b : RiemannSphere, IsIrreducibleAnalyticSubset E (D.projection ⁻¹' {b}) ∧
        ((CurveDivisor.line (CurveDivisor.point b)).pullback D.holomorphic).IsReducedSection
      (fibreDivisorSection D.holomorphic b) (D.projection ⁻¹' {b}) ∧
        arithmeticGenus (fibreDivisorSection D.holomorphic b) = 1 :=
  exists_resolved_elliptic_pencil e hu hk hp h₂

variable {a : M} (D : PencilResolution e a s t) (b : RiemannSphere)

example :
    ∃ j : RiemannSphere → PointBlowup e a, ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j ∧
      D.projection ∘ j = id ∧ range j = range (exceptional e a) :=
  D.exists_exceptional_section

example :
    ∃ (u : H.sections) (w : (transformLine e a H 1).sections),
      u ≠ 0 ∧ w ≠ 0 ∧ u.val a = 0 ∧
      (∀ x, w.val x * (exceptionalSection e a).val x = u.val (blowdown e a x)) ∧
      {x | w.val x = 0} = D.projection ⁻¹' {b} ∧
      D.projection ⁻¹' {b} = strictTransformSet e a {x | u.val x = 0} :=
  D.exists_strict_member b

example :
    Nonempty ((transformLine e a H 1).Iso ((CurveDivisor.line (CurveDivisor.point b)).pullback D.holomorphic)) :=
  D.fibreLineIso b

example :
    ((CurveDivisor.line (CurveDivisor.point b)).pullback D.holomorphic).intersectionNumber (finrank_eq_two e)
      (exceptionalLine e a) = 1 :=
  D.intersection_fibre_exceptional b

example : IsIrreducibleAnalyticSubset E (D.projection ⁻¹' {b}) :=
  D.irreducible_fibre hu hp b

example :
    ((CurveDivisor.line (CurveDivisor.point b)).pullback D.holomorphic).IsReducedSection
      (fibreDivisorSection D.holomorphic b) (D.projection ⁻¹' {b}) :=
  D.reduced_fibre hu hp b

example : IsEllipticFibration E D.projection :=
  D.elliptic hu hp hk

end

section
open LineCocycle PointBlowup holomorphicGerms
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [CompactSpace B] [T2Space B] [ConnectedSpace B]

example {ι : Type*} {L : LineCocycle ℂ B ι} {s t : L.sections} {b : B}
    (hg : curveGenus B ≠ 0) (hd : L.degree = 2)
    (hs : s.val b = 0) (ht : t.val b = 0) (hn : s ≠ 0) :
    ∃ c : ℂ, c • s = t :=
  exists_smul_of_degree_two_vanishing hg hd hs ht hn

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
variable {a : M} {u : (H.power 2).sections}
variable (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (ha : a ∈ commonZeros s t) (hn : ∀ c : ℂ, t ≠ c • s) (hv : u.val a ≠ 0)

example {i : B → M} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)
    (hg : curveGenus B ≠ 0) (hd : (H.pullback hi).degree = 1)
    (hr : H.IsReducedSection s (range i)) (hz : ∀ v : (H.power 2).sections, v.val a = 0)
    (hi' : a ∈ range i) :
    finrank ℂ (H.power 2).sections ≤ finrank ℂ H.sections + 1 :=
  hr.finrank_square_le_of_basePoint hi hg hd hi' hz

example (c b : ℂ) : (commonZeros (t - c • s) (u - b • H.powSection s 2)).Finite :=
  finite_commonZeros_with_square hu hp ha hn hv c b

example (c b : ℂ) (x : M) :
    FiniteDimensional ℂ (IntersectionAlgebra (t - c • s) (u - b • H.powSection s 2) x) ∧
      localIntersection (t - c • s) (u - b • H.powSection s 2) x ≤ 2 :=
  localIntersection_with_square_le_two hu hp ha hn hv c b x

example (c b : ℂ) {x : M} (hx : s.val x ≠ 0)
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ t.val y / s.val y - c) x)
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ u.val y / s.val y ^ 2 - b) x) :
    FiniteDimensional ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hf,ofFun hg}) ∧
      finrank ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hf,ofFun hg}) ≤ 2 :=
  finrank_ratio_pair_le_two hu hp ha hn hv c b hx hf hg

end

section
open LineCocycle PointBlowup
open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  {e : E ≃L[ℂ] ℂ × ℂ} {a : M}
variable (D : PencilResolution e a s t)

example (ha : algebraicDimension E M = 2) (hq : finrank ℂ (holomorphicCohomology E M 1) = 0)
    (h : (0 < canonicalSquare M (finrank_eq_two e) ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber (finrank_eq_two e) C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M (finrank_eq_two e) * A.intersectionNumber (finrank_eq_two e) B =
        (canonicalLine E M).intersectionNumber (finrank_eq_two e) A * (canonicalLine E M).intersectionNumber (finrank_eq_two e) B)))
    (hu : H.intersectionNumber (finrank_eq_two e) H = 1) (hk : (canonicalLine E M).intersectionNumber (finrank_eq_two e) H = -1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber (finrank_eq_two e) C.reducedLine)
    (h₂ : finrank ℂ H.sections = 2) :
    (∃ u : (H.power 2).sections, u.val a ≠ 0) ∨
    ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  D.exists_nonvanishing_square_or_excess ha hq h hu hk hp h₂

end

section
open holomorphicGerms
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M}
variable [IsManifold 𝓘(ℂ,E) ∞ M]
variable {f g : M → ℂ}
variable (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x)
  (hf0 : f x = 0) (hg0 : g x = 0)
  [FiniteDimensional ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hf,ofFun hg})]
  (h : finrank ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hf,ofFun hg}) ≤ 2)
variable [FiniteDimensional ℂ E] (e : E ≃L[ℂ] ℂ × ℂ) (k : Basis (Fin 2) ℂ E)
  (hz : chartWedge k f g x x = 0)


example :
    modelDifferential E ℂ f x ≠ 0 ∨ modelDifferential E ℂ g x ≠ 0 :=
  differential_ne_zero_of_length_le_two hf hg hf0 hg0 h e

example (hd : modelDifferential E ℂ g x ≠ 0) :
    Function.Injective ((modelDifferential E ℂ g x).prod (modelDifferential E ℂ (chartWedge k f g x) x)) :=
  injective_jacobian_of_length_le_two hf hg hf0 hg0 h e k hz hd

example (hd : modelDifferential E ℂ f x ≠ 0) :
    Function.Injective ((modelDifferential E ℂ f x).prod (modelDifferential E ℂ (chartWedge k f g x) x)) :=
  injective_jacobian_left_of_length_le_two hf hg hf0 hg0 h e k hz hd

example : Function.Surjective (modelDifferential E ℂ (chartWedge k f g x) x) :=
  surjective_jacobian_of_length_le_two hf hg hf0 hg0 h e k hz

example : chartWedge k f g x x =
    planeWedge k (modelDifferential E ℂ f x) (modelDifferential E ℂ g x) :=
  chartWedge_self k f g x

example {p q : E →ₗ[ℂ] ℂ} : planeWedge k p q ≠ 0 ↔ Function.Injective (p.prod q) :=
  planeWedge_ne_zero_iff k

end

section
open LineCocycle
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
variable {a : M} {u : (H.power 2).sections}

example (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (ha : a ∈ commonZeros s t) (hn : ∀ c : ℂ, t ≠ c • s) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) {x : M} (hx : s.val x ≠ 0)
    (hz : chartWedge k (fun y ↦ t.val y / s.val y) (fun y ↦ u.val y / s.val y ^ 2) x x = 0) :
    let f := fun y ↦ t.val y / s.val y
    let g := fun y ↦ u.val y / s.val y ^ 2
    Function.Surjective (modelDifferential E ℂ (chartWedge k f g x) x) ∧
      (modelDifferential E ℂ f x ≠ 0 → Function.Injective ((modelDifferential E ℂ f x).prod (modelDifferential E ℂ (chartWedge k f g x) x))) ∧
      (modelDifferential E ℂ f x = 0 → Function.Injective ((modelDifferential E ℂ g x).prod (modelDifferential E ℂ (chartWedge k f g x) x))) :=
  jacobian_parameters_with_square hu hp ha hn hv k hx hz

end

section
open LineCocycle
variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {H : LineCocycle E M ι}
  {x : M} {n : ℕ}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
  (k : Basis (Fin 2) ℂ E) (s t : H.sections) (u : (H.power n).sections)

example (x : M) :
    (weightedJacobian k s t u).val x =
      weightedWedge k n (s.val x) (t.val x) (u.val x)
      (sectionDifferential s x) (sectionDifferential t x) (sectionDifferential u x) :=
  weightedJacobian_apply k s t u x

example : weightedJacobian k t s u = -weightedJacobian k s t u :=
  weightedJacobian_swap k s t u

example (hs : s.val x ≠ 0) :
    (weightedJacobian k s t u).val x =
      s.val x ^ (n + 2) *
      planeWedge k (modelDifferential E ℂ (fun y ↦ t.val y / s.val y) x)
        (modelDifferential E ℂ (fun y ↦ u.val y / s.val y ^ n) x) :=
  weightedJacobian_ratio k s t u hs

example (hs : s.val x = 0) (ht : t.val x = 0) :
    (weightedJacobian k s t u).val x =
      n * u.val x * planeWedge k (sectionDifferential s x) (sectionDifferential t x) :=
  weightedJacobian_basePoint k s t u hs ht

example (hu : u.val x = 0) :
    (weightedJacobian k s t u).val x =
      planeWedge k (sectionBracket s t x) (sectionDifferential u x) :=
  weightedJacobian_of_third_zero k s t hu

example (hs : s.val x ≠ 0) (hz : (weightedJacobian k s t u).val x = 0) :
    sectionDifferential (weightedJacobian k s t u) x =
      s.val x ^ (n + 2) • modelDifferential E ℂ
        (chartWedge k (fun y ↦ t.val y / s.val y) (fun y ↦ u.val y / s.val y ^ n) x) x :=
  sectionDifferential_weightedJacobian k s t u hs hz

end

section
open LineCocycle
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
variable {a : M} {u : (H.power 2).sections} {x : M}

example (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (ha : a ∈ commonZeros s t) (hn : ∀ c : ℂ, t ≠ c • s) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) (hx : s.val x ≠ 0)
    (hz : (weightedJacobian k s t u).val x = 0) :
    let f := fun y ↦ t.val y / s.val y
    let g := fun y ↦ u.val y / s.val y ^ 2
    Function.Surjective (sectionDifferential (weightedJacobian k s t u) x) ∧
      (modelDifferential E ℂ f x ≠ 0 → Function.Injective ((modelDifferential E ℂ f x).prod (sectionDifferential (weightedJacobian k s t u) x))) ∧
      (modelDifferential E ℂ f x = 0 → Function.Injective ((modelDifferential E ℂ g x).prod (sectionDifferential (weightedJacobian k s t u) x))) :=
  weightedJacobian_parameters hu hp ha hn hv k hx hz

variable (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a}) (hv : u.val a ≠ 0) (k : Basis (Fin 2) ℂ E)

example : (weightedJacobian k s t u).val a ≠ 0 :=
  weightedJacobian_ne_at_centre hu hp hs hn ha hv k

example : IsDefiningSection (weightedJacobian k s t u) {x | (weightedJacobian k s t u).val x = 0} :=
  isDefiningSection_weightedJacobian hu hp hs hn ha hv k

example (hK : Nonempty ((canonicalLine E M).Iso (H.power (-1)))) :
    ∃ (e : (H.weightedJacobianLine 2).Iso (H.power 3)) (v : (H.power 3).sections),
      v = e.sectionsEquiv (weightedJacobian k s t u) ∧ v.val a ≠ 0 ∧
      IsDefiningSection v {x | (weightedJacobian k s t u).val x = 0} :=
  exists_ramification_cubic hu hp hs hn ha hv hK k

end

section
open LineCocycle
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
variable {a : M} {u : (H.power 2).sections} {x : M}
variable {v : (H.power 3).sections}

example (s t : H.sections) :
    ∃ c : ℂ, ∀ x : M, s.val x ≠ 0 → t.val x = c * s.val x →
      Function.Surjective (modelDifferential E ℂ (fun y ↦ t.val y / s.val y) x) :=
  exists_regular_ratio_level s t

example (hx : s.val x ≠ 0) :
    sectionBracket s t x = 0 ↔ modelDifferential E ℂ (fun y ↦ t.val y / s.val y) x = 0 :=
  sectionBracket_zero_iff s t hx

variable (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a}) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) (e : (H.weightedJacobianLine 2).Iso (H.power 3))
    (he : v = e.sectionsEquiv (weightedJacobian k s t u))

example : commonZeros v (weightedJacobian k s t v) = {x | x ≠ a ∧ sectionBracket s t x = 0} :=
  commonZeros_cubic_quartic hu hp hs hn ha hv k e he

example : (commonZeros v (weightedJacobian k s t v)).Finite :=
  finite_commonZeros_cubic_quartic hu hp hs hn ha hv k e he

example : {x | x ≠ a ∧ sectionBracket s t x = 0}.Finite :=
  finite_critical_set_of_pencil hu hp hs hn ha hv k e he

example (hk : (canonicalLine E M).intersectionNumber d H = -1)
    (hf : {x | x ≠ a ∧ sectionBracket s t x = 0}.Finite) :
    ∑ x ∈ hf.toFinset, (localIntersection v (weightedJacobian k s t v) x : ℤ) = 12 :=
  sum_localIntersection_critical_set hu hp hs hn ha hv k e he hk hf

end

section
open LineCocycle PointBlowup
open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  {e : E ≃L[ℂ] ℂ × ℂ} {a : M}
variable (D : PencilResolution e a s t)
variable {u : (H.power 2).sections} {v : (H.power 3).sections}
variable (hu : H.intersectionNumber (finrank_eq_two e) H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber (finrank_eq_two e) C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a}) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) (i : (H.weightedJacobianLine 2).Iso (H.power 3))
    (he : v = i.sectionsEquiv (weightedJacobian k s t u))


example {y : PointBlowup e a} (hy : blowdown e a y = a) :
    modelDifferential E ℂ D.projection y ≠ 0 :=
  D.noncritical_exceptional hy

example {y : PointBlowup e a} :
    modelDifferential E ℂ D.projection y = 0 ↔
      blowdown e a y ≠ a ∧ sectionBracket s t (blowdown e a y) = 0 :=
  D.critical_iff ha

example : Set.BijOn (blowdown e a) {y | modelDifferential E ℂ D.projection y = 0}
    {x | x ≠ a ∧ sectionBracket s t x = 0} :=
  D.bijOn_critical ha

example : {y | modelDifferential E ℂ D.projection y = 0}.Finite :=
  D.finite_critical hu hp hs hn ha hv k i he

example (hk : (canonicalLine E M).intersectionNumber (finrank_eq_two e) H = -1)
    (hf : {y | modelDifferential E ℂ D.projection y = 0}.Finite) :
    ∑ y ∈ hf.toFinset,
      (localIntersection v (weightedJacobian k s t v) (blowdown e a y) : ℤ) = 12 :=
  D.sum_critical_lengths hu hp hs hn ha hv k i he hk hf

end

section
open LineCocycle
open scoped Topology
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections} {t : K.sections} {S : Set M}
  {x : M} {z w : M → ℂ}

example (e : E ≃L[ℂ] ℂ × ℂ)
    (hz : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ z x) (hz₀ : z x = 0)
    (hw : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ w x) (hw₀ : w x = 0)
    (hi : Function.Injective ((modelDifferential E ℂ z x).prod (modelDifferential E ℂ w x)))
    (he : ∀ᶠ y in 𝓝 x, w y = 0 ↔ s.val y = 0)
    (hs : IsDefiningSection s S) (ht : t.val x = 0) (h : IsolatedCommonZeroAt s t x) :
    ∃ (g : ℂ → ℂ) (A : M → ℂ), AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧
      analyticOrderAt g 0 = (localIntersection s t x : ℕ∞) ∧
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ A x ∧
      ∀ᶠ y in 𝓝 x, K.coeff t.val (K.indexAt x) y = g (z y) + A y * w y :=
  exists_slice_expansion e hz hz₀ hw hw₀ hi he hs ht h

end

section
open LineCocycle
open scoped Topology
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
variable {a : M} {u : (H.power 2).sections} {x : M}
variable {v : (H.power 3).sections}
variable (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a}) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) (i : (H.weightedJacobianLine 2).Iso (H.power 3))
    (he : v = i.sectionsEquiv (weightedJacobian k s t u))

variable (hx : s.val x ≠ 0) (hz : sectionBracket s t x = 0)
variable (e : E ≃L[ℂ] ℂ × ℂ)


example : weightedJacobian (k.reindex (Equiv.swap 0 1)) t s u = weightedJacobian k s t u :=
  weightedJacobian_reindex_swap k s t u

example : ∃ a : M → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ a x ∧ a x ≠ 0 ∧
      (fun y ↦ v.val y / s.val y ^ 3) =ᶠ[𝓝 x]
        fun y ↦ a y * chartWedge k (fun y ↦ t.val y / s.val y) (fun y ↦ u.val y / s.val y ^ 2) x y :=
  exists_cubic_ratio_unit k s t i he hx

example : Function.Injective ((modelDifferential E ℂ (fun y ↦ u.val y / s.val y ^ 2 - u.val x / s.val x ^ 2) x).prod
      (modelDifferential E ℂ (fun y ↦ v.val y / s.val y ^ 3) x)) :=
  injective_square_cubic_critical hu hp hn ha hv k i he hx hz

example : ∃ (g : ℂ → ℂ) (A : M → ℂ), AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧
      analyticOrderAt g 0 = (localIntersection v (weightedJacobian k s t v) x : ℕ∞) ∧
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ A x ∧
      ∀ᶠ y in 𝓝 x, (H.weightedJacobianLine 3).coeff (weightedJacobian k s t v).val
        ((H.weightedJacobianLine 3).indexAt x) y =
        g (u.val y / s.val y ^ 2 - u.val x / s.val x ^ 2) + A y * (v.val y / s.val y ^ 3) :=
  exists_quartic_expansion hu hp hs hn ha hv k i he hx hz e

example : HasWedgeForm k (fun y ↦ t.val y / s.val y) x
      (localIntersection v (weightedJacobian k s t v) x) :=
  hasWedgeForm_critical_ratio hu hp hs hn ha hv k i he hx hz e

end

section
open LineCocycle PointBlowup
open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  {e : E ≃L[ℂ] ℂ × ℂ} {a : M}
variable (D : PencilResolution e a s t)
variable {u : (H.power 2).sections} {v : (H.power 3).sections}
variable (hu : H.intersectionNumber (finrank_eq_two e) H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber (finrank_eq_two e) C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a}) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) (i : (H.weightedJacobianLine 2).Iso (H.power 3))
    (he : v = i.sectionsEquiv (weightedJacobian k s t u))


example {y : PointBlowup e a} (hy : modelDifferential E ℂ D.projection y = 0) :
    ∃ (b : RiemannSphere) (l : Basis (Fin 2) ℂ E),
      D.projection y ∈ (chartAt ℂ b).source ∧
      HasWedgeForm l (curveParameter b ∘ D.projection) y
        (localIntersection v (weightedJacobian k s t v) (blowdown e a y)) :=
  D.exists_wedgeForm_of_critical hu hp hs hn ha hv k i he hy

end

section
open scoped Topology
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable [FiniteDimensional ℂ E] {x : M} {z w : M → ℂ}
variable {V : ∀ y : M, TangentSpace 𝓘(ℂ,E) y} {m : ℕ}
variable {k : Basis (Fin 2) ℂ E} {f : M → ℂ}

example (p q r : E →ₗ[ℂ] ℂ) :
    planeWedge k q r • p = planeWedge k p r • q - planeWedge k p q • r :=
  planeWedge_reconstruction k p q r

example (e : E ≃ₗ[ℂ] ℂ × ℂ) (p q : E →ₗ[ℂ] ℂ) (a b c d : ℂ)
    (hn : planeWedge k p q ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    Function.Bijective (surfaceVectorFrame e p q a b c d) :=
  bijective_surfaceVectorFrame e p q a b c d k hn hb hc hd

example (h : HasWedgeForm k f x m) (e : E ≃ₗ[ℂ] ℂ × ℂ)
    {d : M → ℂ} (hd : ContinuousAt d x) (hd₀ : d x ≠ 0)
    (hv : (fun y ↦ modelDifferential E E (chartAt E x) y (V y)) =ᶠ[𝓝 x]
      fun y ↦ d y • surfaceVector e (chartDifferential E ℂ f x y)) :
    SurfaceZero V x m :=
  h.surfaceZero e hd hd₀ hv

end

section
open LineCocycle PointBlowup Bundle TauCeti
open scoped Topology TauCeti.ComplexManifold
open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  {e : E ≃L[ℂ] ℂ × ℂ} {a : M}
variable (D : PencilResolution e a s t)
variable {u : (H.power 2).sections} {v : (H.power 3).sections}
variable (hu : H.intersectionNumber (finrank_eq_two e) H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber (finrank_eq_two e) C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a}) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) (i : (H.weightedJacobianLine 2).Iso (H.power 3))
    (he : v = i.sectionsEquiv (weightedJacobian k s t u))

variable {κ : Type*} (R : LineCocycle ℂ RiemannSphere κ)
  (U : ((R.homLine (canonicalLine ℂ RiemannSphere)).pullback D.holomorphic).Hom
    (canonicalLine E (PointBlowup e a)))
  {V : ∀ z : PointBlowup e a, TangentSpace 𝓘(ℂ,E) z}


example {y : PointBlowup e a} (hy : modelDifferential E ℂ D.projection y = 0)
    {j : κ} (hj : D.projection y ∈ R.domain j) (hU : U.val y ≠ 0)
    {c : PointBlowup e a → ℂ} (hc : ContinuousAt c y) (hc₀ : c y ≠ 0)
    (hV : ∀ᶠ z in 𝓝 y, (V z : E) = c z • verticalVector D.holomorphic R U e.toLinearEquiv j z) :
    SurfaceZero V y (localIntersection v (weightedJacobian k s t v) (blowdown e a y)) :=
  D.surfaceZero_critical hu hp hs hn ha hv k i he R U hy hj hU hc hc₀ hV

example (hk : (canonicalLine E M).intersectionNumber (finrank_eq_two e) H = -1)
    (hV : Continuous fun y ↦ TotalSpace.mk' E y (V y))
    (hZ : ∀ y, V y = 0 ↔ modelDifferential E ℂ D.projection y = 0)
    (hL : ∀ y, modelDifferential E ℂ D.projection y = 0 →
      ∃ (j : κ) (c : PointBlowup e a → ℂ), D.projection y ∈ R.domain j ∧ U.val y ≠ 0 ∧
        ContinuousAt c y ∧ c y ≠ 0 ∧
        ∀ᶠ z in 𝓝 y, (V z : E) = c z • verticalVector D.holomorphic R U e.toLinearEquiv j z) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (PointBlowup e a)
    eulerChar (PointBlowup e a) = 12 :=
  D.eulerChar_eq_twelve_of_vertical_germs hu hp hs hn ha hv k i he R U hk hV hZ hL

example (h₁ : firstBettiNumber M = 0) (h₂ : bettiNumber M 2 = 1) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (PointBlowup e a)
    eulerChar (PointBlowup e a) = 4 :=
  PointBlowup.eulerChar_eq_four_of_betti e a h₁ h₂

end

section
open scoped Topology
open Bundle
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [FiniteDimensional ℂ E]
  {x : X} {f : X → ℂ} {U : Set X}

example {V : X → E} :
    Continuous (fun x ↦ TotalSpace.mk' (E := TangentSpace 𝓘(ℂ,E)) E x (V x)) ↔ ∀ x, ContinuousAt (chartVelocity V x) x :=
  continuous_tangent_iff_chartVelocity

example (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hd : modelDifferential E ℂ f x ≠ 0) (hU : U ∈ 𝓝 x) :
    ∃ (V : X → E) (ρ : X → ℝ), Continuous ρ ∧ ρ x = 1 ∧
      (∀ y, 0 ≤ ρ y) ∧ (∀ y, ContinuousAt (chartVelocity V y) y) ∧
      (∀ y, modelDifferential E ℂ f y (V y) = ρ y) ∧
      (∀ y, ρ y = 0 → V y = 0) ∧ (∀ y ∉ U, ∀ᶠ z in 𝓝 y, V z = 0) :=
  exists_nonnegative_scalar_lift hf hd hU

example {S : Set X} (hS : IsCompact S) (ho : IsOpen U) (hU : S ⊆ U)
    (hf : ∀ x ∈ S, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hd : ∀ x ∈ S, modelDifferential E ℂ f x ≠ 0) :
    ∃ (V : X → E) (ρ : X → ℝ), Continuous ρ ∧ (∀ y ∈ S, 0 < ρ y) ∧
      (∀ y, 0 ≤ ρ y) ∧ (∀ y, ContinuousAt (chartVelocity V y) y) ∧
      (∀ y, modelDifferential E ℂ f y (V y) = ρ y) ∧
      (∀ y, ρ y = 0 → V y = 0) ∧ (∀ y ∉ U, ∀ᶠ z in 𝓝 y, V z = 0) :=
  exists_positive_scalar_lift hS ho hU hf hd

end

section
open scoped Topology
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [FiniteDimensional ℂ E]
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) {b : B}

example {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (e : E ≃ₗ[ℂ] F × ℂ) (hr : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    ∃ W : X → E, (∀ x, ContinuousAt (chartVelocity W x) x) ∧
      (∀ x, p x = b → W x ≠ 0) ∧ (∀ x, modelDifferential E ℂ p x (W x) = 0 → W x = 0) ∧
      ∀ x, modelDifferential E ℂ p x = 0 → ∀ᶠ y in 𝓝 x, W y = 0 :=
  exists_transverse_field_of_regular_fibre hp e hr

end

section
open LineCocycle Bundle
open scoped Topology
variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [FiniteDimensional ℂ E] {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (s : B → ℂ)
  [CompactSpace X] [T2Space X] [T2Space B]

example (x : X) : modelDifferential E ℂ p x (weightedVerticalField hp R U e s x) = 0 :=
  modelDifferential_weightedVerticalField hp R U e s x

example (x : X) (hu : U.val x ≠ 0) :
    weightedVerticalField hp R U e s x = 0 ↔ s (p x) = 0 ∨ modelDifferential E ℂ p x = 0 :=
  weightedVerticalField_eq_zero_iff hp R U e s hu

example {b : B} (hr : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hU : ∀ x, U.val x ≠ 0)
    (hs : ∀ i, ContinuousOn (R.coeff s i) (R.domain i)) (hb : ∀ x, s x = 0 → x = b) :
    ∃ V : ∀ x : X, TangentSpace 𝓘(ℂ,E) x,
      (Continuous fun x ↦ TotalSpace.mk' E x (V x)) ∧
      (∀ x, V x = 0 ↔ modelDifferential E ℂ p x = 0) ∧
      ∀ y, modelDifferential E ℂ p y = 0 →
        ∃ (i : κ) (c : X → ℂ), p y ∈ R.domain i ∧ U.val y ≠ 0 ∧ ContinuousAt c y ∧
          c y ≠ 0 ∧ ∀ᶠ z in 𝓝 y, (V z : E) = c z • verticalVector hp R U e i z :=
  exists_field_with_vertical_germs hp R U e s hr hU hs hb

end

section
open LineCocycle Bundle
open scoped Topology
open RiemannSphere
open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] {p : X → RiemannSphere}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (U : (((hyperplane.power (-1)).homLine (canonicalLine ℂ RiemannSphere)).pullback hp).Hom
    (canonicalLine E X))
  (e : E ≃ₗ[ℂ] ℂ × ℂ) [CompactSpace X] [T2Space X]

example (b : RiemannSphere) :
    ∃ s : RiemannSphere → ℂ,
      (∀ i, ContinuousOn ((hyperplane.power (-1)).coeff s i) (hyperplane.domain i)) ∧
      ∀ x, s x = 0 ↔ x = b :=
  exists_continuous_dual_point b

example {b : RiemannSphere}
    (hr : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hU : ∀ x, U.val x ≠ 0) :
    ∃ V : ∀ x : X, TangentSpace 𝓘(ℂ,E) x,
      (Continuous fun x ↦ TotalSpace.mk' E x (V x)) ∧
      (∀ x, V x = 0 ↔ modelDifferential E ℂ p x = 0) ∧
      ∀ y, modelDifferential E ℂ p y = 0 →
        ∃ (i : RiemannSphere) (c : X → ℂ), p y ∈ hyperplane.domain i ∧ U.val y ≠ 0 ∧ ContinuousAt c y ∧
          c y ≠ 0 ∧ ∀ᶠ z in 𝓝 y, (V z : E) = c z • verticalVector hp (hyperplane.power (-1)) U e i z :=
  exists_sphere_field_with_vertical_germs hp U e hr hU

end

section
open PointBlowup LineCocycle TauCeti Module
open scoped TauCeti.ComplexManifold
open Singular

open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  {e : E ≃L[ℂ] ℂ × ℂ} {a : M}
variable (D : PencilResolution e a s t)
variable {u : (H.power 2).sections}
variable (hu : H.intersectionNumber (finrank_eq_two e) H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber (finrank_eq_two e) C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a})

example (hK : Nonempty ((canonicalLine E M).Iso (H.power (-1)))) :
    Nonempty ((((hyperplane.power (-1)).homLine (canonicalLine ℂ RiemannSphere)).pullback
      D.holomorphic).Iso (canonicalLine E (PointBlowup e a))) :=
  D.verticalCanonicalIso hK

example (hK : Nonempty ((canonicalLine E M).Iso (H.power (-1)))) (hv : u.val a ≠ 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (PointBlowup e a)
    eulerChar (PointBlowup e a) = 12 :=
  D.eulerChar_eq_twelve hu hp hs hn ha hK hv

example (hK : Nonempty ((canonicalLine E M).Iso (H.power (-1))))
    (h₁ : firstBettiNumber M = 0) (h₂ : bettiNumber M 2 = 1)
    (w : (H.power 2).sections) : w.val a = 0 :=
  D.square_vanishes_at_base_of_betti hu hp hs hn ha hK h₁ h₂ w

end

section
open LineCocycle Module
open scoped ENat RiemannSphere ProjectivePlane

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}

example (ha : algebraicDimension E M = 2)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    (h₁ : firstBettiNumber M = 0) (h₂ : bettiNumber M 2 = 1)
    (hq : finrank ℂ (holomorphicCohomology E M 1) = 0)
    {ι : Type*} {H : LineCocycle E M ι} (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (hK : Nonempty ((canonicalLine E M).Iso (H.power (-1)))) (hf : finrank ℂ H.sections = 2) :
    ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  PointBlowup.line_excess_of_anticanonical_pencil ha h h₁ h₂ hq hu hp hK hf

example (hm : IsMinimalSurface E M) (hn : ¬ (canonicalLine E M).IsNefOnCurves d) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M → B), IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p) ∨
    Nonempty (M ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) ∨
    firstBettiNumber M + 1 < ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ∨
    (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E M M) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) :=
  rational_bundle_or_plane_or_obstruction hm hn

end

section

open CategoryTheory Opposite TopologicalSpace ANNSComparison
open ANNS.ChapterII ANNS.ChapterIII.ComplexGeometry AnalyticGeometry.CartanSerre

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
variable {ι : Type*} (L : LineCocycle E X ι)

example : (coordinateAtlas E X e).Pure n :=
  ANNSComparison.pure E X e

example (f : X → ℂ) (h : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f) (x : X) :
    (coordinateAtlas E X e).Good f x :=
  (good_iff E X e f x).mpr (h x)

example (U : Opens X) (s : (coordinateAtlas E X e).Ring U) (x : U) :
    (functionsEquiv E X e U s).val x = s.val x := rfl

example (z : ℂ) :
    (structureIso E X e).hom.hom.app (op ⊤) ((coordinateAtlas E X e).object.scalar z) =
      (show (holomorphicStructureSheaf E X).obj.obj (op ⊤) from
        (⟨fun _ ↦ z, contMDiff_const⟩ : HolomorphicFunction E (⊤ : Opens X))) :=
  constants E X e z

example : (SheafOfModules.toSheaf _).obj (changeBase E X e N) = additiveSheaf N :=
  underlying E X e N

example (q : ℕ) :
    let _ := scalarModule (changeBase E X e N) (coordinateAtlas E X e).object.scalar q
    (Underlying.D _ q).obj (changeBase E X e N) ≃ₗ[ℂ] moduleCohomology N q :=
  derivedEquiv E X e N q

example (q : ℕ) (z : ℂ) (x : moduleCohomology N q) :
    (derivedEquiv E X e N q) ((derivedEquiv E X e N q).symm (z • x)) = z • x :=
  (derivedEquiv E X e N q).apply_symm_apply _

example (i : ι) :
    SheafOfModules.unit ((coordinateAtlas E X e).scalarSheaf.over (L.domain i)) ≅
      (changeBase E X e L.moduleSheaf).over (L.domain i) :=
  localModuleIso E X e L i

example : changeBase E X e L.moduleSheaf ≅ (bundle E X e L).sheaf :=
  bundleIso E X e L

example (q : ℕ) :
    let _ := scalarModule (changeBase E X e L.moduleSheaf) (coordinateAtlas E X e).object.scalar q
    (Underlying.D _ q).obj (changeBase E X e L.moduleSheaf) ≃ₗ[ℂ] L.cohomology q :=
  lineComparison E X e L q

-- In the reciprocal coordinate w = 1/z the derivative dz/dw is -z².
open RiemannSphere in
example (c : ℂ ≃L[ℂ] (Fin 1 → ℂ)) {z : ℂ} (hz : z ≠ 0) :
    ((Tangent.bundle (ANNSComparison.pure ℂ RiemannSphere c)).data.transition
      (↑z : RiemannSphere) infinity (↑z : RiemannSphere)).val.det = -(z ^ 2) := by
  refine (ANNSComparison.tangent_det ℂ RiemannSphere c ↑z infinity ↑z
    (mem_chart_source ℂ _) ?_).trans (transition_infinity z hz)
  simp [hz]

example : Tangent.omega (ANNSComparison.pure E X e) n ≅
    changeBase E X e (canonicalLine E X).moduleSheaf :=
  canonicalIso E X e

example {κ : Type*} (K : LineCocycle E X κ) :
    changeBase E X e (L.homLine K).moduleSheaf ≅
      Ringed.InternalHom.homSheaf (X := (coordinateAtlas E X e).object.space.toRingedSpace)
        (changeBase E X e L.moduleSheaf) (changeBase E X e K.moduleSheaf) :=
  SheafMatch.iso E X e L K

example (q : ℕ) :
    let _ := scalarModule (DualSheaf E X e L) (coordinateAtlas E X e).object.scalar q
    (Underlying.D _ q).obj (DualSheaf E X e L) ≃ₗ[ℂ]
      (L.homLine (canonicalLine E X)).cohomology q :=
  dualComparison E X e L q

example (s : (L.homLine (canonicalLine E X)).sections) :
    ∃ c, dualZero E X e L c = s :=
  (dualZero E X e L).surjective s

example {r : ℕ} (hf : HasFrames E X N r) :
    changeBase E X e N ≅ (framedBundle E X e N hf).sheaf :=
  framedBundleIso E X e N hf

example {r : ℕ} (hf : HasFrames E X N r) (q : ℕ) :
    let F : SheafOfModules.{0} (coordinateAtlas E X e).scalarSheaf := (framedBundle E X e N hf).sheaf
    let _ := scalarModule F (coordinateAtlas E X e).object.scalar q
    (Underlying.D _ q).obj F ≃ₗ[ℂ] moduleCohomology N q :=
  cohomologyViaFrames E X e N hf q

end

section
open scoped Topology
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {f g : X → ℂ}
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f) (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ g)
  (hfg : ∀ (y : X) (v w : E),
    modelDifferential E ℂ f y v * modelDifferential E ℂ g y w =
    modelDifferential E ℂ f y w * modelDifferential E ℂ g y v)
  (ho : IsOpenMap f)
variable [SecondCountableTopology X]

example {x : X} (hx : Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) g x)) :
    ∃ a : ℂ → ℂ, AnalyticAt ℂ a (g x) ∧ f =ᶠ[𝓝 x] a ∘ g :=
  exists_scalar_factor_of_cross e hf hg hfg hx

example (c : ℂ) : (g '' (f ⁻¹' {c})).Countable :=
  countable_image_fibre_of_cross e hf hg hfg ho c

example {S : Set X} (hc : IsPreconnected S) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) (h : ∀ z ∈ S, f z = f x) : g y = g x :=
  eqOn_fibre_of_cross e hf hg hfg ho hc hx hy h

end

section
open FibreComponentSpace TopologicalSpace
variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] [T2Space X] [TopologicalSpace B] [T3Space B]
  {p : X → B} (hp : Continuous p)
  (hs : ∀ x : X, ∃ D : ScalarSlice E p, x ∈ D.domain)

example (D : ScalarSlice E p) (x : D.domain) :
    LocallyConnectedSpace ↥(p ⁻¹' {p x.val}) :=
  D.locallyConnectedSpace x

example (D : ScalarSlice E p) (x : D.domain) :
    ∃ (W : Opens X) (i : W ≤ D.domain) (V : Opens ℂ) (q : W → V),
      x.val ∈ W ∧ (∀ y z, y ∈ W → p z = p y → z ∈ W) ∧
      (∀ y, (q y).val = D.coord (Set.inclusion i y)) ∧
      ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q ∧ IsOpenMap q ∧ IsProperMap q :=
  D.exists_proper_slice hp.isProperMap x

example [SecondCountableTopology X] (e : E ≃ₗ[ℂ] ℂ × ℂ) :
    T2Space (FibreComponentSpace p) ∧ IsOpenMap (project p) ∧
      ∃ _ : ChartedSpace ℂ (FibreComponentSpace p),
        IsManifold 𝓘(ℂ) ∞ (FibreComponentSpace p) ∧
        ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (project p) :=
  exists_atlas_of_scalar_slices hp hs e

end

section
open Module Function
open scoped Topology

variable {E X J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {L : Submodule ℤ (J → ℂ)}
  (D : LatticePrimitives E X L)
  [Fintype J] [DiscreteTopology L]
  {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]

example : Continuous D.periodMap := D.continuous_periodMap

example {v : X → J → ℂ} {x : X} (hv : ContinuousAt v x)
    (he : ∀ᶠ y in 𝓝 x, translationProjection L (v y) = D.periodMap y) (j : J) :
    (D.forms j).val x = mvfderiv 𝓘(ℂ,E) (fun y ↦ v y j) x :=
  D.differential_coord hv he j

example : Injective (holomorphicOneForms.curveSection C) :=
  holomorphicOneForms.injective_curveSection

example (A : LatticePrimitives ℂ C L) {q : X → C} (hq : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q)
    (he : A.periodMap ∘ q = D.periodMap) (hi : LinearIndependent ℂ D.forms) :
    LinearIndependent ℂ A.forms :=
  D.linearIndependent_of_comp A hq he hi

variable [FiniteDimensional ℂ E] [T2Space X] [ConnectedSpace X] [CompactSpace X]

example (e : E ≃ₗ[ℂ] ℂ × ℂ) {i : J} (hi : D.forms i ≠ 0)
    (hc : ∀ j x v w, (D.forms i).val x v * (D.forms j).val x w =
      (D.forms i).val x w * (D.forms j).val x v) (x : X) :
    ∃ A : FibreComponentSpace.ScalarSlice E D.periodMap, x ∈ A.domain := by
  let := ChartedSpace.secondCountable_of_sigmaCompact E X
  exact D.exists_scalarSlice e hi hc x

example [IsZLattice ℝ L] [Nonempty J] (d : finrank ℂ E = 2) (hP : plurigenus E X 1 = 0)
    (hi : LinearIndependent ℂ D.forms) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (q : X → C), ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q ∧
      Surjective q ∧ IsOpenMap q ∧ (∀ c, IsConnected (q ⁻¹' {c})) ∧
      Fintype.card J ≤ curveGenus C ∧ ∃ A : LatticePrimitives ℂ C L,
        A.periodMap ∘ q = D.periodMap ∧ LinearIndependent ℂ A.forms :=
  D.exists_period_curve_of_vanishing d hP hi

example (d : finrank ℂ E = 2) (hP : plurigenus E X 1 = 0)
    {q : ℕ} (hq : finrank ℂ (holomorphicCohomology E X 1) = q) (hpos : 0 < q)
    (hb : ((2 * q : ℕ) : ℕ∞) ≤ firstBettiNumber X) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (p : X → C), ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p ∧
      Surjective p ∧ IsOpenMap p ∧ (∀ c, IsConnected (p ⁻¹' {c})) ∧
      q ≤ curveGenus C :=
  exists_curve_of_full_periods_of_plurigenus_one_eq_zero d hP hq hpos hb

end

section
open Module Function LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2}
  (ha : algebraicDimension E X = 2)
  (h : (canonicalLine E X).IsNefOnCurves d)
  (hk : kodairaDimension E X = ⊥)

example :
    (∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (p : X → C), ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p ∧
      Surjective p ∧ IsOpenMap p ∧ (∀ c, IsConnected (p ⁻¹' {c})) ∧
      0 < finrank ℂ (holomorphicCohomology E X 1) ∧ finrank ℂ (holomorphicCohomology E X 1) ≤ curveGenus C) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber d A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  exists_positive_genus_image_or_obstruction ha h hk

variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [CompactSpace C] [T2Space C] [Nontrivial C] {p : X → C}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hc : ∀ c, IsConnected (p ⁻¹' {c}))

example (hpos : 0 < finrank ℂ (holomorphicCohomology E X 1))
    (hl : finrank ℂ (holomorphicCohomology E X 1) ≤ curveGenus C) :
    (curveGenus C = 1 ∧ finrank ℂ (holomorphicCohomology E X 1) = 1 ∧
      firstBettiNumber X = 2 ∧ canonicalSquare X d = 0 ∧
      finrank ℂ (holomorphicCohomology E X 2) = 0 ∧ structureEulerChar E X = 0) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  curve_image_numbers_or_excess ha h hk hp hs hc hpos hl

example :
    (∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (p : X → C)
      (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p),
      Surjective p ∧ IsOpenMap p ∧ (∀ c, IsConnected (p ⁻¹' {c})) ∧
      curveGenus C = 1 ∧ finrank ℂ (holomorphicCohomology E X 1) = 1 ∧
      firstBettiNumber X = 2 ∧ canonicalSquare X d = 0 ∧
      finrank ℂ (holomorphicCohomology E X 2) = 0 ∧ structureEulerChar E X = 0 ∧
      (∀ b, 2 ≤ arithmeticGenus (fibreDivisorSection hp b)) ∧
      ∀ (e : E ≃ₗ[ℂ] ℂ × ℂ) (b : C) (hr : ∀ x, p x = b →
        Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)), 2 ≤ (regularFibreAtlas e hp b hr).genus) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber d A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  exists_genus_one_base_or_obstruction ha h hk

end

section
open Function Module CurveDivisor LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [PreconnectedSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] [ConnectedSpace B] [Nontrivial B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  {ι ν I : Type*} {κ : Type} [Fintype I] {L : LineCocycle E X ι} (A : LineCocycle ℂ B κ)
  {s : I → L.sections} (hi : LinearIndependent ℂ s)
  {H : LineCocycle ℂ B ν} {t : ((H.pullback hp).tensor L).sections}
  (h : ∀ b, ∀ u : L.sections, DividesSection (fibreDivisorSection hp b) u → u = 0)
  {u : H.sections} (hu : u ≠ 0) (hH : finrank ℂ H.sections = 1)
  (ht : ∀ v : L.sections, (H.pullback hp).tensorSections L (H.pullbackSections hp u) v ≠ t)
variable (w : I → (A.tensor H).sections) (a : A.sections)

example : relationMap hp A s t (w,a) = 0 ↔
    ∀ x, ∑ i, (w i).val (p x) * (s i).val x = a.val (p x) * t.val x :=
  relationMap_eq_zero_iff hp A s t w a

example (he : relationMap hp A s t (w,a) = 0) {b : B} (hb : a.val b = 0) :
    ∀ i, (w i).val b = 0 :=
  coefficients_zero_of_relation hp hs hi h he hb

example (he : relationMap hp A s t (w,a) = 0) (ha : a ≠ 0) {b : B} (hb : a.val b = 0) :
    ∃ (κ' : Type) (A' : LineCocycle ℂ B κ') (w' : I → (A'.tensor H).sections) (a' : A'.sections),
      A'.degree = A.degree - 1 ∧ a' ≠ 0 ∧ relationMap hp A' s t (w',a') = 0 :=
  exists_smaller_relation hp hs hi h he ha hb

example : Function.Injective (relationMap hp A s t) :=
  injective_relationMap hp hs hi h hu hH ht A

example :
    Fintype.card I * finrank ℂ (A.tensor H).sections + finrank ℂ A.sections ≤
      finrank ℂ (((A.tensor H).pullback hp).tensor L).sections :=
  finrank_twisted_lower_of_independent hp hs hi h hu hH ht A

example (hg : curveGenus B = 1) (hh : H.degree = 1) (n : ℕ) (hn : 0 < n) :
    (n + 1) * Fintype.card I + n ≤
      finrank ℂ ((((H.power n).tensor H).pullback hp).tensor L).sections :=
  finrank_twisted_lower_of_genus_one hp hs hi h hu ht hg hh n hn

end

section
open Function Module LineCocycle CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [PreconnectedSpace X] [CompactSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [ConnectedSpace B] [T2Space B] [Nontrivial B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hs : Surjective p) (b : B) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (hr : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  {ι : Type*} (L : LineCocycle E X ι)
  (hv : finrank ℂ ((((line (point b)).pullback hp).homLine L).cohomology 1) = 0)
  (hg : curveGenus B = 1)

example (n : ℕ) :
    finrank ℂ ((((line (point b)).power n).pullback hp).tensor L).sections ≤
      (n + 1) * finrank ℂ L.sections :=
  finrank_twist_power_point_le hp hs b e hr L hv n

example {t : (((line (point b)).pullback hp).tensor L).sections}
    (ht : ∀ v : L.sections, ((line (point b)).pullback hp).tensorSections L (fibreDivisorSection hp b) v ≠ t) :
    ∃ (c : B) (u : L.sections), u ≠ 0 ∧ DividesSection (fibreDivisorSection hp c) u :=
  exists_divisible_by_fibre_of_extra hp hs b e hr L hv hg ht

example {c : B} (hc : c ≠ b)
    (hu : 0 < finrank ℂ (((line (point c)).pullback hp).homLine (((line (point b)).pullback hp).tensor L)).sections) :
    ∃ (c : B) (u : L.sections), u ≠ 0 ∧ DividesSection (fibreDivisorSection hp c) u :=
  exists_divisible_by_fibre_of_move hp hs b e hr L hv hg hc hu

example (J : LineCocycle E X ι) (hJ : finrank ℂ (J.cohomology 1) = 0)
    (hm : ∀ A : LineCocycle ℂ B (B × B × B), A.degree = 1 →
      0 < finrank ℂ ((A.pullback hp).tensor J).sections) :
    ∃ (c : B) (s : ((((line (point c)).homLine (line (point b))).pullback hp).tensor J).sections),
      s ≠ 0 :=
  exists_point_difference_twist hp hs b e hr J hJ hg hm

end

section
open Function Module LineCocycle CurveDivisor

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2}
  (ha : algebraicDimension E X = 2)
  (h : (canonicalLine E X).IsNefOnCurves d)
  (hk : kodairaDimension E X = ⊥)
variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [CompactSpace C] [ConnectedSpace C] [T2Space C] [Nontrivial C] {p : X → C}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hz : canonicalSquare X d = 0) (hq : finrank ℂ (holomorphicCohomology E X 1) = 1)

example {m : ℕ} (hm : 2 ≤ m) :
    finrank ℂ (((canonicalLine E X).power m).cohomology 1) = 0 ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  first_canonical_power_zero_or_excess ha h hk hp hs hz hq hm

example {m : ℕ} (hm : 0 < m) {κ : Type*} {A : LineCocycle ℂ C κ} (hA : 0 < A.degree) :
    0 < finrank ℂ ((A.pullback hp).tensor ((canonicalLine E X).power m)).sections ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  positive_twist_sections_or_excess ha h hk hp hs hz hq hm hA

example (hg : curveGenus C = 1) {m : ℕ} (hm : 2 ≤ m) :
    (∃ (P : LineCocycle ℂ C (C × C)), P.degree = 0 ∧
      ∃ s : ((P.pullback hp).tensor ((canonicalLine E X).power m)).sections, s ≠ 0) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  degree_zero_twist_or_excess ha h hk hp hs hz hq hg hm

end

section
open Function Module LineCocycle CurveDivisor

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2} {ι κ τ : Type}
  {R : LineCocycle E X ι} {s : R.sections} {S : Set X}
  {F : LineCocycle E X κ} {L : LineCocycle E X τ} {t : L.sections}
  (hr : R.IsReducedSection s S) (Y : CompactNormalization E S)
  (hf : F.IsNefOnCurves d) (hfr : 0 < F.intersectionNumber d R) (ht : t ≠ 0)

example :
    ∃ k : ℕ, (k : ℤ) ≤ F.intersectionNumber d L ∧
      ((∀ x ∈ S, t.val x = 0) → 0 < k) ∧
      ∃ (j : Type) (A : LineCocycle E X j) (v : A.sections), (∃ x ∈ S, v.val x ≠ 0) ∧
        L.picardClass = R.picardClass ^ k * A.picardClass :=
  hr.exists_strip_component hf hfr ht

example :
    ∃ k : ℕ, (k : ℤ) ≤ F.intersectionNumber d L ∧
      ((∀ x ∈ S, t.val x = 0) → 0 < k) ∧
      (k : ℤ) * R.intersectionNumber d R ≤ L.intersectionNumber d R ∧
      ((k : ℤ) * R.intersectionNumber d R = L.intersectionNumber d R →
        (L.pullback Y.holomorphic).picardClass = (R.pullback Y.holomorphic).picardClass ^ k) :=
  hr.exists_restriction_power Y hf hfr ht

example (hg : 1 ≤ curveGenus Y.Source) (hz : ∀ x ∈ S, t.val x = 0)
    (hk : (canonicalLine E X).intersectionNumber d R = 0)
    (hl : L.intersectionNumber d R = 0) :
    R.intersectionNumber d R = 0 ∧ curveGenus Y.Source = 1 ∧
      IsSmoothHypersurface ℂ E S ∧
      ∃ k : ℕ, 0 < k ∧ (k : ℤ) ≤ F.intersectionNumber d L ∧
        (L.pullback Y.holomorphic).picardClass = (R.pullback Y.holomorphic).picardClass ^ k :=
  hr.genus_one_of_zero_intersections Y hg hf hfr ht hz hk hl

example (hg : curveGenus Y.Source = 1) (hs : IsSmoothHypersurface ℂ E S) :
    ((canonicalLine E X).pullback Y.holomorphic).picardClass =
      (R.pullback Y.holomorphic).picardClass⁻¹ :=
  hr.canonical_restriction_of_genus_one d Y hg hs

variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [CompactSpace C] [T2Space C] [ConnectedSpace C] [Nontrivial C]
  {p : X → C} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : C)

example (hs : Surjective (p ∘ Y.map)) :
    0 < ((line (point b)).pullback hp).intersectionNumber d R :=
  hr.intersection_pos_of_horizontal hp b d Y hs

example (hg : 1 ≤ curveGenus C)
    (hfl : 0 < ((line (point b)).pullback hp).intersectionNumber d L)
    (hn : (canonicalLine E X).IsNefOnCurves d)
    (hl : (canonicalLine E X).intersectionNumber d L = 0)
    (ho : ∀ A : LineCocycle E X X, (canonicalLine E X).intersectionNumber d A = 0 →
      L.intersectionNumber d A = 0) :
    ∃ (S : Set X) (D : IsAnalyticHypersurface E S) (Y : CompactNormalization E S),
      Surjective (p ∘ Y.map) ∧
      0 < ((line (point b)).pullback hp).intersectionNumber d D.reducedLine ∧
      (canonicalLine E X).intersectionNumber d D.reducedLine = 0 ∧
      D.reducedLine.intersectionNumber d D.reducedLine = 0 ∧ curveGenus Y.Source = 1 ∧
      IsSmoothHypersurface ℂ E S ∧
      ∃ k : ℕ, 0 < k ∧
        (k : ℤ) ≤ ((line (point b)).pullback hp).intersectionNumber d L ∧
        (L.pullback Y.holomorphic).picardClass = (D.reducedLine.pullback Y.holomorphic).picardClass ^ k :=
  exists_horizontal_elliptic_component hp b hg hfl hn hl ho ht

end

section
open Function Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2} {ι κ τ : Type*}
  {R : LineCocycle E X ι} {s : R.sections} {S : Set X}
  {F : LineCocycle E X κ} {J : LineCocycle E X τ}
  (ha : algebraicDimension E X = 2)
  (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 1)
  (hf : F.IsNefOnCurves d) (hr : R.IsReducedSection s S) (Y : CompactNormalization E S)
  (hs : IsSmoothHypersurface ℂ E S)

example :
    finrank ℂ (J.pullback Y.holomorphic).sections ≤
      finrank ℂ J.sections + finrank ℂ ((R.homLine J).cohomology 1) :=
  hr.finrank_pullback_le d Y hs J

example (ht : (J.pullback Y.holomorphic).IsTrivial)
    (hpos : F.intersectionNumber d (canonicalLine E X) < F.intersectionNumber d (R.homLine J))
    (he : (canonicalLine E X).intersectionNumber d (R.homLine J) ≤
      (R.homLine J).intersectionNumber d (R.homLine J)) :
    (∃ v : J.sections, v ≠ 0) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  exists_section_of_trivial_restriction_or_excess ha hq hf hr Y hs ht hpos he

example (ht : (J.pullback Y.holomorphic).IsTrivial)
    (hfJ : 0 < F.intersectionNumber d J)
    (hkr : (canonicalLine E X).intersectionNumber d R = 0)
    (hkj : (canonicalLine E X).intersectionNumber d J = 0)
    (hrr : R.intersectionNumber d R = 0)
    (hjr : J.intersectionNumber d R = 0) (hjj : J.intersectionNumber d J = 0) :
    (∃ n : ℕ, 0 < n ∧ ∃ v : (J.power n).sections, v ≠ 0) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  exists_power_of_trivial_restriction_or_excess ha hq hf hr Y hs ht hfJ hkr hkj hrr hjr hjj

end

section
open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2} {ι : Type} {κ τ : Type*}
  {R : LineCocycle E X ι} {s : R.sections} {S : Set X}
  {F : LineCocycle E X κ} {L : LineCocycle E X τ}
  (ha : algebraicDimension E X = 2)
  (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 1)
  (hf : F.IsNefOnCurves d) (hr : R.IsReducedSection s S) (Y : CompactNormalization E S)
  (hs : IsSmoothHypersurface ℂ E S)
  (hg : curveGenus Y.Source = 1)
  (hz : canonicalSquare X d = 0) (hk : kodairaDimension E X = ⊥)
  (hfk : 0 < F.intersectionNumber d (canonicalLine E X))
  (hkr : (canonicalLine E X).intersectionNumber d R = 0)
  (hrr : R.intersectionNumber d R = 0)

example :
    (∀ l : ℕ, 0 < l → (R.pullback Y.holomorphic).picardClass ^ l ≠ 1) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  normal_power_ne_one_or_excess ha hq hf hr Y hs hg hz hk hfk hkr hrr

example (hfl : 0 < F.intersectionNumber d L)
    (hkl : (canonicalLine E X).intersectionNumber d L = 0)
    (hlr : L.intersectionNumber d R = 0) (hll : L.intersectionNumber d L = 0)
    {k : ℕ} (he : (L.pullback Y.holomorphic).picardClass =
      (R.pullback Y.holomorphic).picardClass ^ k) :
    (∃ n : ℕ, 0 < n ∧
      ∃ v : ((L.tensor ((canonicalLine E X).power k)).power n).sections, v ≠ 0) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  exists_shift_power_or_excess ha hq hf hr Y hs hg hz hfk hkr hrr hfl hkl hlr hll he

end

section
open Function Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2} {ι κ τ : Type}
  {R : LineCocycle E X ι} {s : R.sections} {S : Set X}
  {F : LineCocycle E X κ} {L : LineCocycle E X τ} {t : L.sections}

example (hr : R.IsReducedSection s S) (Y : CompactNormalization E S)
    (hg : curveGenus Y.Source = 1) (hs : IsSmoothHypersurface ℂ E S)
    (hf : F.IsNefOnCurves d) (hfr : 0 < F.intersectionNumber d R)
    (hrr : R.intersectionNumber d R = 0) (hlr : L.intersectionNumber d R = 0)
    (ht : t ≠ 0) (hi : ∀ l : ℕ, 0 < l → (R.pullback Y.holomorphic).picardClass ^ l ≠ 1)
    {k n a : ℕ} (ha : 0 < a)
    (he : (((L.tensor ((canonicalLine E X).power k)).power n).pullback Y.holomorphic).picardClass =
      (R.pullback Y.holomorphic).picardClass ^ a) :
    ∃ j : ℕ, k < j ∧ (j : ℤ) ≤ F.intersectionNumber d L ∧
      (L.pullback Y.holomorphic).picardClass = (R.pullback Y.holomorphic).picardClass ^ j :=
  hr.exists_larger_exponent Y hg hs hf hfr hrr hlr ht hi ha he

end

section
open Function Module LineCocycle CurveDivisor

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2}
  (ha : algebraicDimension E X = 2)
  (h : (canonicalLine E X).IsNefOnCurves d)
  (hk : kodairaDimension E X = ⊥)
variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [CompactSpace C] [ConnectedSpace C] [T2Space C] [Nontrivial C] {p : X → C}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p) (b : C)
  (hz : canonicalSquare X d = 0) (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 1)
  (hg : 1 ≤ curveGenus C)
  {ι : Type} {L : LineCocycle E X ι} {t : L.sections}
  (hf : 0 < ((line (point b)).pullback hp).intersectionNumber d (canonicalLine E X))
  (hfl : 0 < ((line (point b)).pullback hp).intersectionNumber d L)
  (hkl : (canonicalLine E X).intersectionNumber d L = 0)
  (ho : ∀ R : LineCocycle E X X, (canonicalLine E X).intersectionNumber d R = 0 →
    L.intersectionNumber d R = 0) (ht : t ≠ 0)
  (hll : L.intersectionNumber d L = 0)

example {k n : ℕ} (hn : 0 < n)
    {v : ((L.tensor ((canonicalLine E X).power k)).power n).sections} (hv : v ≠ 0) :
    (∃ j : ℕ, k < j ∧ (j : ℤ) ≤ ((line (point b)).pullback hp).intersectionNumber d L ∧
      ∃ (S : Set X) (D : IsAnalyticHypersurface E S) (Y : CompactNormalization E S),
      (canonicalLine E X).intersectionNumber d D.reducedLine = 0 ∧
      D.reducedLine.intersectionNumber d D.reducedLine = 0 ∧ curveGenus Y.Source = 1 ∧
      IsSmoothHypersurface ℂ E S ∧
      (L.pullback Y.holomorphic).picardClass = (D.reducedLine.pullback Y.holomorphic).picardClass ^ j) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  larger_exponent_of_shift_or_excess ha h hk hp hs b hz hq hg hf hfl hkl ho ht hn hv

example :
    ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  second_excess_of_effective_shift ha h hk hp hs b hz hq hg hf hfl hkl ho ht hll

end

section
open Function Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2}
  (ha : algebraicDimension E X = 2)
  (h : (canonicalLine E X).IsNefOnCurves d)
  (hk : kodairaDimension E X = ⊥)
variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [CompactSpace C] [ConnectedSpace C] [T2Space C] [Nontrivial C] {p : X → C}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hz : canonicalSquare X d = 0) (hq : finrank ℂ (holomorphicCohomology E X 1) = 1)

example (hg : curveGenus C = 1) :
    ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  second_excess_of_genus_one_base ha h hk hp hs hz hq hg

example :
    kodairaDimension E X ≠ ⊥ ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber d A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  kodairaDimension_ne_bot_of_nef_or_obstruction ha h

example (d : finrank ℂ E = 2) :
    ((canonicalLine E X).IsNefOnCurves d ↔
      IsMinimalSurface E X ∧ (algebraicDimension E X ≤ 1 ∨ kodairaDimension E X ≠ ⊥)) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber d A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  canonical_curve_test_or_obstruction d

end

section
open Function Module LineCocycle holomorphicOneForms

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (hm : IsMinimalSurface E X) (hk : kodairaDimension E X = 0)

example {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ) ∞ C] [CompactSpace C] [ConnectedSpace C] [T2Space C] [Nontrivial C]
    {p : X → C} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
    (hc : ∀ b, IsConnected (p ⁻¹' {b})) : curveGenus C ≤ 1 :=
  hm.curveGenus_le_one_of_kodairaDimension_zero hk hp hc

example (e : Basis (Fin 2) ℂ E) {α β : holomorphicOneForms E X} (h : wedge e α β ≠ 0) :
    Injective ((wedge e α).prod (wedge e β)) :=
  injective_wedge_pair e h

example (hq : 2 ≤ finrank ℂ (holomorphicCohomology E X 1))
    (hb : ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤ firstBettiNumber X) :
    finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ plurigenus E X 1 = 1 :=
  hm.irregularity_of_full_periods_of_kodairaDimension_zero hk rfl hb hq

example (ht : 0 < canonicalOrder E X)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2) (hb : 4 ≤ firstBettiNumber X) :
    IsComplexTorus E X :=
  hm.torus_of_full_periods_of_kodairaDimension_zero hk ht hq hb

example (ht : 0 < canonicalOrder E X)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 1) (hb : firstBettiNumber X = 2) :
    IsBiellipticSurface E X :=
  hm.bielliptic_of_full_periods_of_kodairaDimension_zero hk ht hq hb

example (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 2) :
    firstBettiNumber X = ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ∨
    ∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber d A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) :=
  firstBetti_eq_twice_irregularity_or_obstruction d ha

end

section
open Function Module LineCocycle Matrix

example {I : Type} [Fintype I] {Q : Matrix I I ℤ}
    (hs : Q.IsSymm) (hn : ∀ x, x ⬝ᵥ Q *ᵥ x ≤ 0)
    {x : I → ℤ} (hx : x ⬝ᵥ Q *ᵥ x = 0) (y : I → ℤ) : y ⬝ᵥ Q *ᵥ x = 0 :=
  IntersectionMatrix.dotProduct_eq_zero_of_nonpos hs hn hx y

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X]
  {ι μ ν : Type} {L : LineCocycle E X ι} {s : L.sections}
  {J : LineCocycle E X μ} {t : J.sections} {R : LineCocycle E X ν} {a : R.sections}
  (D : IsCompactDivisor s) (d : finrank ℂ E = 2)
  (hJ : {x | t.val x = 0} ⊆ {x | s.val x = 0})
  (hR : {x | a.val x = 0} ⊆ {x | s.val x = 0})
  (h₀ : ∀ i, (D.componentDivisor i).degree d L = 0)

example : J.intersectionNumber d J ≤ 0 :=
  D.square_nonpos_of_supported d hJ h₀

example (hj : J.intersectionNumber d J = 0) : J.intersectionNumber d R = 0 :=
  D.orthogonal_of_supported_of_square_zero d hJ hR h₀ hj

example (hz : ∃ x, s.val x = 0) :
    ∃ (μ : Type) (F : LineCocycle E X μ) (u : F.sections) (B : IsCompactDivisor u),
      DividesSection u s ∧ B.IsNumericallyConnected d ∧ F.intersectionNumber d F = 0 :=
  D.exists_numericallyConnected_isotropic_part d h₀ hz

example (h : J.IsNefOnCurves d) (ho : J.intersectionNumber d L = 0) :
    J.intersectionNumber d R = 0 :=
  D.orthogonal_of_supported_of_nef h ho hR

example [ConnectedSpace X] (hm : IsMinimalSurface E X) (hk : kodairaDimension E X = 0)
    {m : ℕ} {u : ((canonicalLine E X).power m).sections} (hu : u ≠ 0)
    (hz : ∃ x, u.val x = 0) :
    ∃ (ι : Type) (F : LineCocycle E X ι) (s : F.sections) (D : IsCompactDivisor s),
      DividesSection s u ∧ D.IsNumericallyConnected hm.dimension ∧
      F.intersectionNumber hm.dimension F = 0 ∧
      (canonicalLine E X).intersectionNumber hm.dimension F = 0 ∧
      arithmeticGenus s = 1 ∧
      (∀ i, (D.componentDivisor i).degree hm.dimension ((canonicalLine E X).tensor F) = 0) ∧
      finrank ℂ (moduleCohomology (divisorStructureModule s) 1) = 1 :=
  hm.exists_genus_one_part_of_kodairaDimension_zero hk hu hz

end

section
open Function Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {ι : Type*} {F : LineCocycle E X ι} {s : F.sections}
  {m : ℕ} {u : ((canonicalLine E X).power m).sections}
  (hs : s ≠ 0) (hu : u ≠ 0) (hd : DividesSection s u)
  (hm : IsMinimalSurface E X) (hk : kodairaDimension E X = 0)
  (ha : algebraicDimension E X = 2)
  (hb : ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤ firstBettiNumber X)
  (hg : finrank ℂ (holomorphicCohomology E X 2) = plurigenus E X 1)
  (hf : F.intersectionNumber hm.dimension F = 0)
  (ho : (canonicalLine E X).intersectionNumber hm.dimension F = 0)

example (n : ℕ) : finrank ℂ (((canonicalLine E X).tensor F).power n).sections ≤
    plurigenus E X ((m + 1) * n) :=
  hd.finrank_adjoint_power_le hs hu n

example (ht : 0 < finrank ℂ (((canonicalLine E X).tensor F).power (↑(m + 1 : ℕ))).sections) :
    0 < plurigenus E X 1 :=
  hd.plurigenus_one_pos_of_successor hs hu hk.le ht

example (ht : let T := ((canonicalLine E X).tensor F).power (↑(m + 1 : ℕ))
              0 < finrank ℂ (T.cohomology 1) ∧ Subsingleton (T.cohomology 2)) :
    finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ plurigenus E X 1 = 1 :=
  hm.irregularity_of_successor_adjoint hs hu hd hk ha hb hg hf ho ht

example : ((¬ ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2)) ∧
      finrank ℂ (holomorphicCohomology E X 2) = plurigenus E X 1 ∧
      finrank ℂ ((canonicalLine E X).cohomology 2) = 1) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
      finrank ℂ (J.cohomology 2) :=
  top_comparisons_or_line_discrepancy

example (d : finrank ℂ E = 2) (D : IsCompactDivisor s)
    (hc : D.IsNumericallyConnected d) (hgen : arithmeticGenus s = 1)
    (hdeg : ∀ i, (D.componentDivisor i).degree d ((canonicalLine E X).tensor F) = 0)
    (ht : 0 < finrank ℂ ((canonicalLine E X).cohomology 2))
    (hp : 0 < m) (hno : ¬ ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2)) :
    let T := ((canonicalLine E X).tensor F).power (↑(m + 1 : ℕ))
    0 < finrank ℂ (T.cohomology 1) ∧ Subsingleton (T.cohomology 2) :=
  D.successor_cohomology_of_component_degrees d hc hgen hdeg ht hp hu hs hno

example (hp : 0 < m) (hz : ∃ x, u.val x = 0) :
    (finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ plurigenus E X 1 = 1 ∧
      4 ≤ firstBettiNumber X ∧
      ∃ (ι : Type) (F : LineCocycle E X ι) (s : F.sections),
        s ≠ 0 ∧ DividesSection s u ∧ IsConnected {x | s.val x = 0} ∧
        finrank ℂ (moduleCohomology (divisorStructureModule s) 1) = 1) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber hm.dimension A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
      finrank ℂ (J.cohomology 2) :=
  hm.irregularity_of_pluricanonical_divisor_or_obstruction hk hu ha hp hz

end

section
open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {ι κ ν : Type*} {L : LineCocycle E X ι} {A : LineCocycle E X κ}
  {B : LineCocycle E X ν} {s : A.sections} {t : B.sections}

example (hs : s ≠ 0) (hb : finrank ℂ B.sections ≤ 1)
    (he : A.picardClass = B.picardClass) : DividesSection s t :=
  dividesSection_of_finrank_le_one_of_picardClass_eq hs t hb he

example (hl : (L.power (↑(2 : ℕ))).IsTrivial) (h : ¬ L.IsTrivial)
    (ht : t ≠ 0) (hb : finrank ℂ (B.power (↑(2 : ℕ))).sections ≤ 1)
    (he : A.picardClass * L.picardClass = B.picardClass) : Subsingleton A.sections :=
  subsingleton_of_torsion_difference_of_power_bound (n := 2) (by decide) hl h ht hb he

end

section
open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {ι : Type} {F : LineCocycle E X ι} {s : F.sections}
  {m : ℕ} {u : ((canonicalLine E X).power m).sections}
  (hs : s ≠ 0) (hu : u ≠ 0) (hd : DividesSection s u)
  (hk : kodairaDimension E X ≤ 0)
  {v : (canonicalLine E X).sections} (hv : v ≠ 0)
  (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 2)
  (hb : 3 ≤ firstBettiNumber X)
  (hc : IsPreconnected {x | s.val x = 0})
  (hg : finrank ℂ (moduleCohomology (divisorStructureModule s) 1) = 1)
  (hχ : finrank ℂ (holomorphicCohomology E X 1) ≤
    1 + finrank ℂ (holomorphicCohomology E X 2))

example {κ : Type*} {A : LineCocycle E X κ} (ht : A.IsTorsion) (hn : ¬ A.IsTrivial) :
    Subsingleton (A.Hom (canonicalLine E X)) ∧
      Subsingleton ((F.homLine A).Hom (canonicalLine E X)) :=
  hd.subsingleton_torsion_maps hs hu hk hv ht hn

example : ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  hd.second_excess_of_torsion_restriction hs hu hk hv d ha hb hc hg hχ

end

section
open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (hm : IsMinimalSurface E X) (hk : kodairaDimension E X = 0)
  (ha : algebraicDimension E X = 2)

example {m : ℕ} (hp : 0 < m) {u : ((canonicalLine E X).power m).sections}
    (hu : u ≠ 0) (hz : ∃ x, u.val x = 0) :
    (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber hm.dimension A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
      finrank ℂ (J.cohomology 2) :=
  hm.obstruction_of_pluricanonical_zero hk ha hp hu hz

example : 0 < canonicalOrder E X ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber hm.dimension A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
      finrank ℂ (J.cohomology 2) :=
  hm.canonicalOrder_pos_of_kodairaDimension_zero_or_obstruction hk ha

end

section
open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (hm : IsMinimalSurface E X) (hk : kodairaDimension E X = 0)
  (ha : algebraicDimension E X = 2)

example (ht : 0 < canonicalOrder E X)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 0) :
    IsK3Surface E X ∨ IsEnriquesSurface E X ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  k3_or_enriques_of_irregularity_zero_or_excess hm.dimension ha ht hq

example : (IsK3Surface E X ∨ IsEnriquesSurface E X ∨ IsBiellipticSurface E X ∨ IsComplexTorus E X) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber hm.dimension A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
      finrank ℂ (J.cohomology 2) :=
  hm.kodaira_zero_classes_or_obstruction hk ha

example (d : finrank ℂ E = 2) (h : IsK3Surface E X ∨ IsEnriquesSurface E X ∨ IsBiellipticSurface E X ∨ IsComplexTorus E X) :
    (IsK3Surface E X ↔ firstBettiNumber X = 0 ∧ canonicalOrder E X = 1) ∧
      (IsEnriquesSurface E X ↔ firstBettiNumber X = 0 ∧ canonicalOrder E X = 2) ∧
      (IsBiellipticSurface E X ↔ firstBettiNumber X = 2) ∧
      (IsComplexTorus E X ↔ firstBettiNumber X = 4) :=
  recognition_of_k3_enriques_bielliptic_or_torus d h

example (d : finrank ℂ E = 2) (h : IsK3Surface E X ∨ IsEnriquesSurface E X ∨ IsBiellipticSurface E X ∨ IsComplexTorus E X) :
    IsMinimalSurface E X ∧ kodairaDimension E X = 0 :=
  minimal_kodaira_zero_of_k3_enriques_bielliptic_or_torus d h

example (d : finrank ℂ E = 2) :
    (IsMinimalSurface E X ∧ kodairaDimension E X = 0 ↔
      IsK3Surface E X ∨ IsEnriquesSurface E X ∨ IsBiellipticSurface E X ∨ IsComplexTorus E X) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber d A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
      finrank ℂ (J.cohomology 2) :=
  minimal_kodaira_zero_iff_or_obstruction d ha

example (d : finrank ℂ E = 2) (h : IsK3Surface E X ∨ IsEnriquesSurface E X ∨ IsBiellipticSurface E X ∨ IsComplexTorus E X)
    (hb : firstBettiNumber X = ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) :
    ((IsK3Surface E X ∧ finrank ℂ (holomorphicCohomology E X 1) = 0 ∧ plurigenus E X 1 = 1) ∨
      (IsEnriquesSurface E X ∧ finrank ℂ (holomorphicCohomology E X 1) = 0 ∧ plurigenus E X 1 = 0) ∨
      (IsBiellipticSurface E X ∧ finrank ℂ (holomorphicCohomology E X 1) = 1 ∧ plurigenus E X 1 = 0) ∨
      (IsComplexTorus E X ∧ finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ plurigenus E X 1 = 1)) :=
  hodge_cases_of_k3_enriques_bielliptic_or_torus d h hb

example :
    ((IsK3Surface E X ↔ finrank ℂ (holomorphicCohomology E X 1) = 0 ∧ plurigenus E X 1 = 1) ∧
      (IsEnriquesSurface E X ↔ finrank ℂ (holomorphicCohomology E X 1) = 0 ∧ plurigenus E X 1 = 0) ∧
      (IsBiellipticSurface E X ↔ finrank ℂ (holomorphicCohomology E X 1) = 1 ∧ plurigenus E X 1 = 0) ∧
      (IsComplexTorus E X ↔ finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ plurigenus E X 1 = 1)) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber hm.dimension A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
      finrank ℂ (J.cohomology 2) :=
  hm.kodaira_zero_hodge_recognition_or_obstruction hk ha

end

section
open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X) (ha : algebraicDimension E X = 2) (hk : kodairaDimension E X = 0)

example : firstPluricanonicalDegree E X = firstPluricanonicalDegree E M.Space :=
  M.firstPluricanonicalDegree_eq

example : canonicalOrder E X = if M.steps = 0 then canonicalOrder E M.Space else 0 :=
  M.canonicalOrder_eq_ite_steps

example (N : MinimalModel E X) : canonicalOrder E M.Space = canonicalOrder E N.Space :=
  M.canonicalOrder_eq_canonicalOrder N

example : IsMinimalSurface E X ↔ canonicalSquare X M.finrank = 0 :=
  M.minimal_iff_square_zero_of_kodairaDimension_zero hk

example : (IsK3Surface E M.Space ∨ IsEnriquesSurface E M.Space ∨ IsBiellipticSurface E M.Space ∨ IsComplexTorus E M.Space) ∨
      (∃ A : LineCocycle E M.Space (Fin 2 → M.Space), 0 < A.intersectionNumber M.finrank A ∧
        firstBettiNumber M.Space < ((2 * finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E M.Space M.Space, finrank ℂ (J.homLine (canonicalLine E M.Space)).sections ≠
      finrank ℂ (J.cohomology 2) :=
  M.kodaira_zero_classes_or_obstruction ha hk

example :
    (firstPluricanonicalDegree E X = canonicalOrder E M.Space ∧
      0 < canonicalOrder E M.Space ∧
      (∀ n : ℕ, plurigenus E X n = if canonicalOrder E M.Space ∣ n then 1 else 0)) ∨
      (∃ A : LineCocycle E M.Space (Fin 2 → M.Space), 0 < A.intersectionNumber M.finrank A ∧
        firstBettiNumber M.Space < ((2 * finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E M.Space M.Space, finrank ℂ (J.homLine (canonicalLine E M.Space)).sections ≠
      finrank ℂ (J.cohomology 2) :=
  M.kodaira_zero_period_or_obstruction ha hk

example : ((IsK3Surface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 0 ∧
        firstPluricanonicalDegree E X = 1) ∧
      (IsEnriquesSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 0 ∧
        firstPluricanonicalDegree E X = 2) ∧
      (IsBiellipticSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 2) ∧
      (IsComplexTorus E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 4)) ∨
      (∃ A : LineCocycle E M.Space (Fin 2 → M.Space), 0 < A.intersectionNumber M.finrank A ∧
        firstBettiNumber M.Space < ((2 * finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E M.Space M.Space, finrank ℂ (J.homLine (canonicalLine E M.Space)).sections ≠
      finrank ℂ (J.cohomology 2) :=
  M.betti_recognition_of_algebraicDimension_two_or_obstruction ha

example : ((IsK3Surface E M.Space ↔ kodairaDimension E X = 0 ∧
        Module.finrank ℂ (holomorphicCohomology E X 1) = 0 ∧ plurigenus E X 1 = 1) ∧
      (IsEnriquesSurface E M.Space ↔ kodairaDimension E X = 0 ∧
        Module.finrank ℂ (holomorphicCohomology E X 1) = 0 ∧ plurigenus E X 1 = 0) ∧
      (IsBiellipticSurface E M.Space ↔ kodairaDimension E X = 0 ∧
        Module.finrank ℂ (holomorphicCohomology E X 1) = 1 ∧ plurigenus E X 1 = 0) ∧
      (IsComplexTorus E M.Space ↔ kodairaDimension E X = 0 ∧
        Module.finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ plurigenus E X 1 = 1)) ∨
      (∃ A : LineCocycle E M.Space (Fin 2 → M.Space), 0 < A.intersectionNumber M.finrank A ∧
        firstBettiNumber M.Space < ((2 * finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E M.Space M.Space, finrank ℂ (J.homLine (canonicalLine E M.Space)).sections ≠
      finrank ℂ (J.cohomology 2) :=
  M.hodge_recognition_of_algebraicDimension_two_or_obstruction ha

example : ((firstPluricanonicalDegree E X = 1 ∨ firstPluricanonicalDegree E X = 2 ∨
      firstPluricanonicalDegree E X = 3 ∨ firstPluricanonicalDegree E X = 4 ∨
      firstPluricanonicalDegree E X = 6) ∧ plurigenus E X 12 = 1 ∧
      (∀ n : ℕ, plurigenus E X (n + 12) = plurigenus E X n)) ∨
      (∃ A : LineCocycle E M.Space (Fin 2 → M.Space), 0 < A.intersectionNumber M.finrank A ∧
        firstBettiNumber M.Space < ((2 * finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E M.Space M.Space, finrank ℂ (J.homLine (canonicalLine E M.Space)).sections ≠
      finrank ℂ (J.cohomology 2) :=
  M.kodaira_zero_plurigenera_or_obstruction ha hk

end

section
open Module LineCocycle
open scoped ENat RiemannSphere ProjectivePlane

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 2)

example (hk : kodairaDimension E X = ⊥) :
    ((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : X → B), IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p) ∨
    Nonempty (X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber hm.dimension A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      (∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
        finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E X X) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
          finrank ℂ (J.cohomology 2) :=
  hm.ruled_or_plane_of_algebraicDimension_two_or_obstruction ha hk

example :
    ((kodairaDimension E X = ⊥ ∧
        ((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
            (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
            (p : X → B), IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p) ∨
          Nonempty (X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane))) ∨
      (kodairaDimension E X = 0 ∧
        (IsK3Surface E X ∨ IsEnriquesSurface E X ∨
          IsBiellipticSurface E X ∨ IsComplexTorus E X)) ∨
      (kodairaDimension E X = 1 ∧ IsProperlyEllipticSurface E X) ∨
      (kodairaDimension E X = 2 ∧ IsSurfaceOfGeneralType E X)) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber hm.dimension A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      (∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
        finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E X X) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
          finrank ℂ (J.cohomology 2) :=
  hm.classification_of_algebraicDimension_two_or_obstruction ha

example (M : MinimalModel E X) :
    ((kodairaDimension E X = ⊥ ∧
        ((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
            (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
            (p : M.Space → B), IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p) ∨
          Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane))) ∨
      (kodairaDimension E X = 0 ∧
        (IsK3Surface E M.Space ∨ IsEnriquesSurface E M.Space ∨
          IsBiellipticSurface E M.Space ∨ IsComplexTorus E M.Space)) ∨
      (kodairaDimension E X = 1 ∧ IsProperlyEllipticSurface E M.Space) ∨
      (kodairaDimension E X = 2 ∧ IsSurfaceOfGeneralType E M.Space)) ∨
      (∃ A : LineCocycle E M.Space (Fin 2 → M.Space), 0 < A.intersectionNumber M.finrank A ∧
        firstBettiNumber M.Space < ((2 * Module.finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) ∨
      (∃ J : LineCocycle E M.Space M.Space, Module.finrank ℂ (J.homLine (canonicalLine E M.Space)).sections ≠
        Module.finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E M.Space M.Space) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, Module.finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
          Module.finrank ℂ (J.cohomology 2) :=
  M.classification_of_algebraicDimension_two_or_obstruction ha

end

section
open Module LineCocycle
open scoped Topology ENat RiemannSphere ProjectivePlane

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

example (b : ℂ) : Filter.Tendsto (fun z : ℂ ↦ jacobian ProjectivePlane.pivotChange (z,b))
    (Bornology.cobounded ℂ) (𝓝 0) :=
  ProjectivePlane.tendsto_jacobian_pivotChange b

example (e : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) (d : finrank ℂ E = 2)
    {m : ℕ} (hm : 0 < m) : canonicalPower E X (m : ℤ) = ⊥ :=
  ProjectivePlane.canonicalPower_eq_bot_of_plane e d hm

example {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] [Nontrivial B] {p : X → B} (d : finrank ℂ E = 2)
    (h : IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p) :
    kodairaDimension E X = ⊥ :=
  h.kodairaDimension_eq_bot_of_sphere d

example (d : finrank ℂ E = 2) (h : (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : X → B), IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p) ∨
    Nonempty (X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)) :
    kodairaDimension E X = ⊥ :=
  kodairaDimension_eq_bot_of_ruled_or_plane d h

example (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 2) :
    (((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : X → B), IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p) ∨
    Nonempty (X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)) ↔
      kodairaDimension E X = ⊥) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber hm.dimension A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      (∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
        finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E X X) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
          finrank ℂ (J.cohomology 2) :=
  hm.negative_recognition_of_algebraicDimension_two_or_obstruction ha

example (M : MinimalModel E X) (ha : algebraicDimension E X = 2) :
    (((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M.Space → B), IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p) ∨
    Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)) ↔
      kodairaDimension E X = ⊥) ∨
      (∃ A : LineCocycle E M.Space (Fin 2 → M.Space), 0 < A.intersectionNumber M.finrank A ∧
        firstBettiNumber M.Space < ((2 * Module.finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) ∨
      (∃ J : LineCocycle E M.Space M.Space, Module.finrank ℂ (J.homLine (canonicalLine E M.Space)).sections ≠
        Module.finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E M.Space M.Space) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, Module.finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
          Module.finrank ℂ (J.cohomology 2) :=
  M.negative_recognition_of_algebraicDimension_two_or_obstruction ha

end

section

-- Serre duality for line bundles and vanishing above the dimension.
open IsManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X]
variable {ι : Type*} (L : LineCocycle E X ι)

example {n q l : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (h : q + l = n) :
    L.cohomology q ≃ₗ[ℂ] Module.Dual ℂ ((L.homLine (canonicalLine E X)).cohomology l) :=
  L.serreCohomologyEquiv e h

example {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (y : (L.homLine (canonicalLine E X)).sections)
    (f : Module.Dual ℂ (L.homLine (canonicalLine E X)).sections) :
    ∃ ξ : L.cohomology n, L.topCohomologyEquiv e ξ y = f y := by
  obtain ⟨x, rfl⟩ := (L.topCohomologyEquiv e).surjective f
  exact ⟨x, rfl⟩

example (hd : finrank ℂ E = 2) :
    finrank ℂ (L.cohomology 2) = finrank ℂ (L.homLine (canonicalLine E X)).sections := by
  exact (congrArg (fun j : ℕ => finrank ℂ (L.cohomology j)) hd.symm).trans
    L.finrank_top_cohomology

example (hd : finrank ℂ E = 2) :
    finrank ℂ (L.cohomology 1) = finrank ℂ ((L.homLine (canonicalLine E X)).cohomology 1) :=
  L.finrank_serre hd.symm

example (hd : finrank ℂ E = 2) (x y : L.cohomology 3) : x = y :=
  (L.subsingleton_cohomology_of_finrank_lt (q := 3) (by omega)).elim x y

example (hd : finrank ℂ E = 2) :
    finrank ℂ ((canonicalLine E X).cohomology 1) = finrank ℂ (holomorphicCohomology E X 1) :=
  SerreDuality.dual_canonical E X (ANNSComparison.model E hd) (by decide)

example (hd : finrank ℂ E = 2) :
    finrank ℂ (holomorphicCohomology E X 2) = finrank ℂ (canonicalLine E X).sections :=
  SerreDuality.dual_structure E X (ANNSComparison.model E hd)

example (hd : finrank ℂ E = 2) :
    Subsingleton (holomorphicCohomology E X 3) :=
  SerreDuality.vanishes_structure E X (ANNSComparison.model E hd) (by decide)
end

section
open Module
open scoped ENat

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

example (f : X → X) (h : IsModificationOffFinite E f) (d : finrank ℂ E = 2) :
    Function.Bijective (FirstHomology.map (⟨f,h.holomorphic.continuous⟩ : C(X,X))) :=
  h.bijective_firstHomology_map d.ge

example : firstBettiNumber ProjectivePlane = 0 := ProjectivePlane.firstBettiNumber_eq_zero

example (h : IsRationalSurface E X) : Subsingleton (FirstHomology X) :=
  h.subsingleton_firstHomology

example {g : ℕ} (h : IsRuledSurface E X g) (hg : 0 < g) :
    1 < firstBettiNumber X := h.one_lt_firstBettiNumber hg

example (M N : MinimalModel E X) {c c' : SurfaceClass}
    (h : M.HasClass c) (h' : N.HasClass c') : c = c' := M.class_unique N h h'

example (M : MinimalModel E X) (h : M.HasClass .enriques) :
    firstBettiNumber X = 0 ∧ firstPluricanonicalDegree E X = 2 :=
  (show kodairaDimension E X = 0 ∧ firstBettiNumber X = 0 ∧ firstPluricanonicalDegree E X = 2
    from M.matches_of_hasClass h).2

example (M : MinimalModel E X) (he : ∃ c, M.HasClass c) :
    IsSecondaryKodairaSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 1 :=
  (M.kodaira_surface_recognition he).2

example (M : MinimalModel E X) (he : ∃ c, M.HasClass c) :
    M.HasClass .properlyElliptic ↔ kodairaDimension E X = 1 :=
  M.hasClass_iff_matches_of_exists he .properlyElliptic

end

section
open Module LineCocycle CurveDivisor
open scoped RiemannSphere

example {G : Type*} [AddCommGroup G] [Module ℤ G] {B : LinearMap.BilinForm ℤ G}
    (hs : B.IsSymm) (hu : Function.Surjective B) (k f : G)
    (hc : ∀ x, 2 ∣ B x x - B k x) (h₀ : B f f = 0) (hk : B k f = -2) :
    ∃ x, B f x = 1 := exists_pairing_one_of_isotropic hs hu k f hc h₀ hk

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {d : finrank ℂ E = 2} {ι : Type} {F : LineCocycle E X ι}
variable {u : F.sections} {S : Set X}

example (ha : algebraicDimension E X = 2)
    (h₂ : Subsingleton (holomorphicCohomology E X 2)) (hf : F.intersectionNumber d F = 0)
    (hk : (canonicalLine E X).intersectionNumber d F = -2) :
    ∃ A : LineCocycle E X X, F.intersectionNumber d A = 1 :=
  exists_intersection_one_of_isotropic ha h₂ hf hk

example (h : F.IsNefOnCurves d) (ha : algebraicDimension E X = 2)
    (hf : F.intersectionNumber d F = 0)
    (hk : (canonicalLine E X).intersectionNumber d F = -2)
    (hne : ¬ ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2)) :
    ∃ (κ : Type) (A : LineCocycle E X κ), F.intersectionNumber d A = 1 ∧
      finrank ℂ A.sections + 1 < finrank ℂ (F.tensor A).sections :=
  h.exists_jump_of_isotropic ha hf hk hne

example (hr : F.IsReducedSection u S) (hi : IsIrreducibleAnalyticSubset E S)
    (h : F.IsNefOnCurves d) (ha : algebraicDimension E X = 2)
    (hf : F.intersectionNumber d F = 0)
    (hk : (canonicalLine E X).intersectionNumber d F = -2)
    (hne : ¬ ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2)) :
    ∃ (A : LineCocycle E X X) (s : A.sections) (t : (F.tensor A).sections),
      F.intersectionNumber d A = 1 ∧ Dense {x | s.val x ≠ 0} ∧
      Dense {x | t.val x ≠ 0} ∧ (commonZeros s t).Finite :=
  hr.exists_twisted_pair_of_isotropic hi h ha hf hk hne

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B] {p : X → B}

example (h : IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p) (d : finrank ℂ E = 2) (b : B) :
    (canonicalLine E X).intersectionNumber d ((line (point b)).pullback h.1) = -2 :=
  (h.sphere_fibre_numbers d b).2.2.2

example (h : IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 2) (hg : curveGenus B = 0)
    (hne : ¬ ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2)) :
    ∃ (F : LineCocycle E X B) (v w : F.sections),
      (∀ x, v.val x ≠ 0 ∨ w.val x ≠ 0) ∧ F.intersectionNumber d F = 0 ∧
      ∃ (A : LineCocycle E X X) (s : A.sections) (t : (F.tensor A).sections),
        F.intersectionNumber d A = 1 ∧ Dense {x | s.val x ≠ 0} ∧
        Dense {x | t.val x ≠ 0} ∧ (commonZeros s t).Finite :=
  h.exists_twisted_pair_of_genus_zero d ha hg hne

end

section
open Module LineCocycle PointBlowup
open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {ι κ : Type} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections}

example (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
    (hs : Dense {x | s.val x ≠ 0}) (ht : Dense {x | t.val x ≠ 0})
    (hf : (commonZeros s t).Finite) (ha : a ∈ commonZeros s t) :
    ∃ m : ℕ, 0 < m ∧ ∃ u : (transformLine e a L m).sections, ∃ v : (transformLine e a K m).sections,
      Dense {x | u.val x ≠ 0} ∧ Dense {x | v.val x ≠ 0} ∧ (commonZeros u v).Finite :=
  exists_paired_transform e a hs ht hf ha

example (e : E ≃L[ℂ] ℂ × ℂ) (a : X) (n : ℕ) (u : L.Hom K) (x : PointBlowup e a) :
    (transformHom e a n u).val x = u.val (blowdown e a x) :=
  transformHom_apply e a n u x

example (u v : L.Hom K) (huv : ∀ x, u.val x ≠ 0 ∨ v.val x ≠ 0)
    (he : commonZeros s t = ∅) :
    ∃ b : Fin 3 → K.sections, ∀ x, (fun j ↦ (b j).val x) ≠ 0 :=
  exists_generating_triple u v huv he

example (d : finrank ℂ E = 2)
    (hs : Dense {x | s.val x ≠ 0}) (ht : Dense {x | t.val x ≠ 0})
    (hf : (commonZeros s t).Finite)
    (u v : L.Hom K) (huv : ∀ x, u.val x ≠ 0 ∨ v.val x ≠ 0)
    (he : K.intersectionNumber d K = L.intersectionNumber d K + 1) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace E Z)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Z) (_ : CompactSpace Z) (_ : T2Space Z)
      (_ : ConnectedSpace Z) (π : Z → X), IsModificationOffFinite E π ∧
      ∃ (μ : Type) (H : LineCocycle E Z μ), H.intersectionNumber d H = 1 ∧
        ∃ b : Fin 3 → H.sections, ∀ x, (fun j ↦ (b j).val x) ≠ 0 :=
  exists_triple_on_modification d hs ht hf u v huv he

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B] {p : X → B}

example (h : IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 2) (hg : curveGenus B = 0)
    (hne : ¬ ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2)) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace E Z)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Z) (_ : CompactSpace Z) (_ : T2Space Z)
      (_ : ConnectedSpace Z) (π : Z → X), IsModificationOffFinite E π ∧
      ∃ (μ : Type) (H : LineCocycle E Z μ), H.intersectionNumber d H = 1 ∧
        ∃ b : Fin 3 → H.sections, ∀ x, (fun j ↦ (b j).val x) ≠ 0 :=
  h.exists_triple_of_genus_zero d ha hg hne

end

section
open Module LineCocycle ProjectivePlane

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {d : finrank ℂ E = 2} {ι : Type*} {H : LineCocycle E X ι}
  (b : Fin 3 → H.sections) (h : ∀ x, (fun j ↦ (b j).val x) ≠ 0)

example {κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
    {s : L.sections} {t : K.sections}
    (hu : L.intersectionNumber d K = 1) (hs : Dense {x | s.val x ≠ 0})
    (hf : (commonZeros s t).Finite) :
    ∃ x, commonZeros s t = {x} ∧
      Function.Injective ((sectionDifferential s x).prod (sectionDifferential t x)) :=
  exists_unique_transverse_of_finite hu hs hf

example {i : Fin 3} {p : ProjectivePlane}
    (hp : p ∈ (affine i).source) :
    threeSectionMap b h ⁻¹' {p} =
      commonZeros (b (i.succAbove 0) - (affine i p).1 • b i)
        (b (i.succAbove 1) - (affine i p).2 • b i) :=
  threeSectionMap_fibre b h hp

example (hu : H.intersectionNumber d H ≠ 0) :
    Function.Surjective (threeSectionMap b h) :=
  surjective_threeSectionMap_of_ne_zero b h hu

example (hu : H.intersectionNumber d H = 1) (p : ProjectivePlane)
    (hf : (threeSectionMap b h ⁻¹' {p}).Finite) :
    ∃ x, threeSectionMap b h ⁻¹' {p} = {x} ∧
      IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ (threeSectionMap b h) x :=
  regular_singleton_of_finite_threeSectionMap_fibre b h hu p hf

end

section
open Module LineCocycle

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  {f : X → Y} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ f)
  [CompactSpace X] [ConnectedSpace X] [T2Space X] [T2Space Y] [Infinite Y]
  {ι : Type*} {H : LineCocycle E X ι}

example (x : X) : (jacobianHom hf).val x = (modelDifferential E E f x).det :=
  jacobianHom_eq_det hf x

example (hp : IsProperMap f) (hs : Function.Surjective f) {S : Set Y} (hS : S.Finite)
    (hr : ∀ y ∉ S, ∃ x, f ⁻¹' {y} = {x} ∧ IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ f x) :
    IsModificationOffFinite E f :=
  isModificationOffFinite_of_regular_singletons hf hp hs hS hr

example (d : finrank ℂ E = 2) (hs : Function.Surjective f)
    (heq : ∀ y : Y, ∃ s t : H.sections, s ≠ 0 ∧ f ⁻¹' {y} = commonZeros s t) :
    {y | (f ⁻¹' {y}).Infinite}.Finite :=
  finite_infinite_fibres_of_surjective hf d hs heq

example (d : finrank ℂ E = 2) (hs : Function.Surjective f)
    (heq : ∀ y : Y, ∃ s t : H.sections, s ≠ 0 ∧ f ⁻¹' {y} = commonZeros s t)
    (hr : ∀ y : Y, (f ⁻¹' {y}).Finite →
      ∃ x, f ⁻¹' {y} = {x} ∧ IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ f x) :
    IsModificationOffFinite E f :=
  isModificationOffFinite_of_fibre_equations hf d hs heq hr

end

section
open Module LineCocycle
open scoped ENat ProjectivePlane RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {d : finrank ℂ E = 2} {ι : Type*} {H : LineCocycle E X ι}
  (b : Fin 3 → H.sections) (h : ∀ x, (fun j ↦ (b j).val x) ≠ 0)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [T2Space Y] (e : Y ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)

example (hu : H.intersectionNumber d H = 1) :
    IsModificationOffFinite E (e.symm ∘ threeSectionMap b h) :=
  isModificationOffFinite_threeSectionMap b h e hu

end

section
open Module LineCocycle
open scoped ProjectivePlane

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {Z : Type} [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℂ,E) ∞ Z]
  [CompactSpace Z] [T2Space Z] [ConnectedSpace Z] {π : Z → X}
  {ι : Type*} {H : LineCocycle E Z ι}

example (d : finrank ℂ E = 2)
    (hπ : IsModificationOffFinite E π) (hu : H.intersectionNumber d H = 1)
    (b : Fin 3 → H.sections) (h : ∀ x, (fun j ↦ (b j).val x) ≠ 0) :
    IsRationalSurface E X :=
  isRationalSurface_of_triple_on_modification d hπ hu b h

example {g : ℕ} (h : IsRuledSurface E X g) (ha : algebraicDimension E X = 2)
    (hne : ¬ ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2)) :
    IsRationalSurface E X ↔ g = 0 :=
  h.isRationalSurface_iff_genus_zero ha hne

end

section
open Module LineCocycle

open scoped ENat RiemannSphere ProjectivePlane

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X)

example (ha : algebraicDimension E X = 1) :
    ∃! c, M.HasClass c :=
  M.existsUnique_hasClass_of_exists (M.exists_hasClass_of_algebraicDimension_one ha)

example (h₀ : algebraicDimension E M.Space = 0 →
      IsClassVII E M.Space ∨ IsK3Surface E M.Space ∨ IsComplexTorus E M.Space)
    (h₂ : algebraicDimension E X = 2 →
      (kodairaDimension E X = ⊥ ∧
        ((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
            (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
            (p : M.Space → B), IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p) ∨
          Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane))) ∨
      (kodairaDimension E X = 0 ∧
        (IsK3Surface E M.Space ∨ IsEnriquesSurface E M.Space ∨
          IsBiellipticSurface E M.Space ∨ IsComplexTorus E M.Space)) ∨
      (kodairaDimension E X = 1 ∧ IsProperlyEllipticSurface E M.Space) ∨
      (kodairaDimension E X = 2 ∧ IsSurfaceOfGeneralType E M.Space))
    (htop : ∀ J : LineCocycle E M.Space M.Space, Module.finrank ℂ (J.cohomology 2) ≤
      Module.finrank ℂ (J.homLine (canonicalLine E M.Space)).sections) :
    ∃ c, M.HasClass c :=
  M.exists_hasClass_of_cases h₀ h₂ htop

example (N : MinimalModel E X) (hM : ∃ c, M.HasClass c) (hN : ∃ c, N.HasClass c) :
    M.HasClass .rational ↔ N.HasClass .rational :=
  M.hasClass_iff_of_exists N hM hN .rational

example (d : finrank ℂ E = 2)
    (he : ∀ M : MinimalModel E X, ∃ c, M.HasClass c) :
    (∃ M : MinimalModel E X, ∃ c, M.HasClass c) ∧
      (∃! c : SurfaceClass, ∀ M : MinimalModel E X, M.HasClass c) ∧
      (∀ M : MinimalModel E X, ∀ c : SurfaceClass,
        M.HasClass c ↔ c.Matches (kodairaDimension E X) (firstBettiNumber X)
          (firstPluricanonicalDegree E X)) :=
  ten_classes_of_membership d he

end

section
open Module LineCocycle
open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} (f : IsEllipticFibration E p)

example : ∃ A : LineCocycle ℂ B B, ∃ v : (A.pullback f.holomorphic).Hom (canonicalLine E X), v ≠ 0 :=
  f.exists_hom_canonical_from_base

example (ha : algebraicDimension E X ≤ 1) {i : RiemannSphere → X}
    (C : IsExceptionalCurveOfFirstKind E i)
    {ι : Type*} (A : LineCocycle ℂ B ι) :
    (A.pullback f.holomorphic).degreeOnCurve C.holomorphic = 0 :=
  f.degreeOnExceptional_pullback_eq_zero ha C A

example {i j : RiemannSphere → X} (C : IsExceptionalCurveOfFirstKind E i)
    (D : IsExceptionalCurveOfFirstKind E j) (d : finrank ℂ E = 2)
    (ha : algebraicDimension E X ≤ 1) (hne : Set.range i ≠ Set.range j) :
    Disjoint (Set.range i) (Set.range j) :=
  C.disjoint_of_algebraicDimension_le_one D d ha hne

end

section
open Module
open scoped RiemannSphere

variable {E X Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℂ,E) ∞ Z] [T2Space Z]
  [FiniteDimensional ℂ E] [hK : CompactSpace X] [hX : ConnectedSpace X]
  {p : X → Y} {q : X → Z}

example {n d : ℕ} (hp : IsBlowdownSequence E n p) (hy : IsMinimalSurface E Y)
    (ha : algebraicDimension E X ≤ 1) (hq : IsBlowdownSequence E d q) :
    d ≤ n ∧ ∃! r : Z → Y, IsBlowdownSequence E (n - d) r ∧ r ∘ q = p :=
  hp.existsUnique_factor_of_algebraicDimension_le_one hy ha hq

example {n d : ℕ} (hp : IsBlowdownSequence E n p) (hy : IsMinimalSurface E Y)
    (ha : algebraicDimension E X ≤ 1) (hq : IsBlowdownSequence E d q) (hz : IsMinimalSurface E Z) :
    n = d ∧ ∃! φ : Y ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Z, ∀ x, φ (p x) = q x :=
  hp.comparison_of_algebraicDimension_le_one hy ha hq hz

end

section
open Module LineCocycle
open scoped ENat RiemannSphere ProjectivePlane

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X) (N : MinimalModel E X)

example (ha : algebraicDimension E X ≤ 1) (x y : X) :
    M.projection x = M.projection y ↔ N.projection x = N.projection y :=
  M.projection_eq_iff_of_algebraicDimension_le_one N ha x y

example (h₂ : algebraicDimension E X = 2 →
      (kodairaDimension E X = ⊥ ∧
        ((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
            (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
            (p : M.Space → B), IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p) ∨
          Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane))) ∨
      (kodairaDimension E X = 0 ∧
        (IsK3Surface E M.Space ∨ IsEnriquesSurface E M.Space ∨
          IsBiellipticSurface E M.Space ∨ IsComplexTorus E M.Space)) ∨
      (kodairaDimension E X = 1 ∧ IsProperlyEllipticSurface E M.Space) ∨
      (kodairaDimension E X = 2 ∧ IsSurfaceOfGeneralType E M.Space))
    {c : SurfaceClass} (hc : M.HasClass c) (hr : c ≠ .rational) (hu : c ≠ .ruled) :
    M.steps = N.steps ∧
    ∃! φ : M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ N.Space,
      ∀ x, φ (M.projection x) = N.projection x :=
  M.comparison_of_hasClass_of_cases N h₂ hc hr hu

example (d : finrank ℂ E = 2)
    (h₀ : ∀ M : MinimalModel E X, algebraicDimension E M.Space = 0 →
      IsClassVII E M.Space ∨ IsK3Surface E M.Space ∨ IsComplexTorus E M.Space)
    (h₂ : ∀ M : MinimalModel E X, algebraicDimension E X = 2 →
      (kodairaDimension E X = ⊥ ∧
        ((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
            (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
            (p : M.Space → B), IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p) ∨
          Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane))) ∨
      (kodairaDimension E X = 0 ∧
        (IsK3Surface E M.Space ∨ IsEnriquesSurface E M.Space ∨
          IsBiellipticSurface E M.Space ∨ IsComplexTorus E M.Space)) ∨
      (kodairaDimension E X = 1 ∧ IsProperlyEllipticSurface E M.Space) ∨
      (kodairaDimension E X = 2 ∧ IsSurfaceOfGeneralType E M.Space))
    (htop : ∀ (M : MinimalModel E X) (J : LineCocycle E M.Space M.Space),
      Module.finrank ℂ (J.cohomology 2) ≤
      Module.finrank ℂ (J.homLine (canonicalLine E M.Space)).sections) :
    (∃ M : MinimalModel E X, ∃ c, M.HasClass c) ∧
      (∃! c : SurfaceClass, ∀ M : MinimalModel E X, M.HasClass c) ∧
      (∀ M : MinimalModel E X, ∀ c : SurfaceClass,
        M.HasClass c ↔ c.Matches (kodairaDimension E X) (firstBettiNumber X)
          (firstPluricanonicalDegree E X)) ∧
      (∀ (M N : MinimalModel E X) (c : SurfaceClass), M.HasClass c →
        c ≠ .rational → c ≠ .ruled →
        M.steps = N.steps ∧ ∃! φ : M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ N.Space,
          ∀ x, φ (M.projection x) = N.projection x) :=
  ten_classes_and_comparison_of_cases d h₀ h₂ htop

end

section SurfaceClassification

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

example (d : finrank ℂ E = 2) :
    ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤ firstBettiNumber X + 1 :=
  SurfaceAnalysis.Potentials.twice_irregularity_le d

example {d : finrank ℂ E = 2} {ι : Type} (L : LineCocycle E X ι)
    (h : 0 < L.intersectionNumber d L) :
    ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤ firstBettiNumber X :=
  SurfaceAnalysis.Curvature.full_periods_of_positive_square L h

example (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 2) :
    firstBettiNumber X = ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) :=
  firstBetti_eq_twice_irregularity_of_algebraicDimension_two d ha

example {d : finrank ℂ E = 2} {ι κ : Type*} (A : LineCocycle E X ι)
    (ha : algebraicDimension E X = 2) (hA : 0 < A.intersectionNumber d A)
    (L : LineCocycle E X κ) (ho : A.intersectionNumber d L = 0) :
    L.intersectionNumber d L ≤ 0 := by
  have h := LineCocycle.intersection_index_inequality ha hA L
  rw [ho, zero_pow (by decide : 2 ≠ 0)] at h
  exact nonpos_of_mul_nonpos_right h hA

example (d : finrank ℂ E = 2) (hm : IsMinimalSurface E X) (ha : algebraicDimension E X ≤ 1) :
    (canonicalLine E X).IsNefOnCurves d :=
  (canonical_curve_test d).mpr ⟨hm, .inl ha⟩

example (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (hb : firstBettiNumber X = 4) :
    ∃ M : MinimalModel E X, IsComplexTorus E M.Space := by
  obtain ⟨⟨M⟩, h⟩ := recognition_of_algebraicDimension_zero d ha
  exact ⟨M, (h M).2.2.mpr hb⟩

example (M : MinimalModel E X) (ha : algebraicDimension E X = 0)
    (hb : firstBettiNumber X = 0) : IsK3Surface E M.Space :=
  ((recognition_of_algebraicDimension_zero M.finrank ha).2 M).2.1.mpr hb

example (M : MinimalModel E X) (ha : algebraicDimension E X = 0)
    (hb : firstBettiNumber X = 1) : IsClassVII E M.Space :=
  ((recognition_of_algebraicDimension_zero M.finrank ha).2 M).1.mpr hb

example (M : MinimalModel E X) (ha : algebraicDimension E X = 0)
    (hk : kodairaDimension E X ≠ ⊥) : canonicalOrder E M.Space = 1 := by
  rcases M.classification_of_algebraicDimension_zero ha with h | h
  · exact (hk h.2.1).elim
  · exact h.2.1

example (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 0)
    (hv : ¬ IsClassVII E X) (ht : ¬ IsComplexTorus E X) : IsK3Surface E X :=
  ((hm.classification_of_algebraicDimension_zero ha).resolve_left hv).resolve_right ht

example (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 2)
    (hk : kodairaDimension E X = 0) {m : ℕ} (hp : 0 < m)
    (s : ((canonicalLine E X).power m).sections) (hs : s ≠ 0) :
    ∀ x, s.val x ≠ 0 :=
  hm.pluricanonical_ne_zero_of_kodaira_zero hk ha hp hs

example (M : MinimalModel E X) (ha : algebraicDimension E X = 2)
    (hk : kodairaDimension E X = 0) (h : firstBettiNumber X = 2) :
    IsBiellipticSurface E M.Space :=
  (M.betti_recognition_of_algebraicDimension_two ha).2.2.1.mpr ⟨hk, h⟩

example (M : MinimalModel E X) (ha : algebraicDimension E X = 2)
    (hk : kodairaDimension E X = 0) (hq : finrank ℂ (holomorphicCohomology E X 1) = 0)
    (hp : plurigenus E X 1 = 0) : IsEnriquesSurface E M.Space :=
  (M.hodge_recognition_of_algebraicDimension_two ha).2.1.mpr ⟨hk, hq, hp⟩

example (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 2)
    (hk : kodairaDimension E X = 0) (n : ℕ) :
    plurigenus E X (n + 12) = plurigenus E X n :=
  (plurigenera_of_kodaira_zero_of_algebraicDimension_two d ha hk).2.2 n

example (M : MinimalModel E X) (ha : algebraicDimension E X = 2)
    (hk : kodairaDimension E X = 1) : IsProperlyEllipticSurface E M.Space := by
  rcases M.classification_of_algebraicDimension_two ha with ⟨h, _⟩ | ⟨h, _⟩ | h | ⟨h, _⟩
  · rw [hk] at h
    norm_num at h
  · rw [hk] at h
    norm_num at h
  · exact h.2
  · rw [hk] at h
    norm_num at h

example (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 2)
    (hk : kodairaDimension E X = 2) : IsSurfaceOfGeneralType E X := by
  rcases hm.classification_of_algebraicDimension_two ha with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | h
  · rw [hk] at h
    norm_num at h
  · rw [hk] at h
    norm_num at h
  · rw [hk] at h
    norm_num at h
  · exact h.2

end SurfaceClassification

section EnriquesKodaira

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

example (d : finrank ℂ E = 2) : ∃ M : MinimalModel E X, ∃ c, M.HasClass c :=
  (enriques_kodaira_classification (X := X) d).1

example (d : finrank ℂ E = 2) : ∃! c, ∀ M : MinimalModel E X, M.HasClass c :=
  (enriques_kodaira_classification (X := X) d).2.1

example (M : MinimalModel E X) : ∃! c, M.HasClass c :=
  M.existsUnique_hasClass

example (M N : MinimalModel E X) (c : SurfaceClass) : M.HasClass c ↔ N.HasClass c :=
  M.hasClass_iff N c

variable (M : MinimalModel E X)

example : IsRationalSurface E M.Space ↔ kodairaDimension E X = ⊥ ∧ firstBettiNumber X = 0 :=
  M.hasClass_iff_matches .rational

example : IsClassVII E M.Space ↔ kodairaDimension E X = ⊥ ∧ firstBettiNumber X = 1 :=
  M.hasClass_iff_matches .classVII

example : (∃ g : ℕ, 0 < g ∧ IsRuledSurface E M.Space g) ↔
    kodairaDimension E X = ⊥ ∧ 1 < firstBettiNumber X :=
  M.hasClass_iff_matches .ruled

example : IsEnriquesSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 0 ∧
    firstPluricanonicalDegree E X = 2 :=
  M.hasClass_iff_matches .enriques

example : IsBiellipticSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 2 :=
  M.hasClass_iff_matches .bielliptic

example : IsPrimaryKodairaSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 3 :=
  (M.kodaira_surface_recognition M.exists_hasClass).1

example : IsSecondaryKodairaSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 1 :=
  (M.kodaira_surface_recognition M.exists_hasClass).2

example : IsK3Surface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 0 ∧
    firstPluricanonicalDegree E X = 1 :=
  M.hasClass_iff_matches .k3

example : IsComplexTorus E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 4 :=
  M.hasClass_iff_matches .torus

example : IsProperlyEllipticSurface E M.Space ↔ kodairaDimension E X = 1 :=
  M.hasClass_iff_matches .properlyElliptic

example : IsSurfaceOfGeneralType E M.Space ↔ kodairaDimension E X = 2 :=
  M.hasClass_iff_matches .generalType

example (N : MinimalModel E X) (h : IsClassVII E M.Space) :
    ∃! φ : M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ N.Space, ∀ x, φ (M.projection x) = N.projection x :=
  (M.comparison_of_hasClass N (c := .classVII) h (by intro e; cases e) (by intro e; cases e)).2

example (N : MinimalModel E X) (hk : kodairaDimension E X = 2) : M.steps = N.steps :=
  (M.comparison_of_hasClass N ((M.hasClass_iff_matches .generalType).mpr hk)
    (by intro e; cases e) (by intro e; cases e)).1

end EnriquesKodaira

section
open Module
open scoped ENat RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X) {c : SurfaceClass}

example {g : ℕ} (h : IsRuledSurface E X g) : algebraicDimension E X = 2 :=
  h.algebraicDimension_eq_two

example {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] [CompactSpace B] [ConnectedSpace B] {p : M.Space → B}
    (h : IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p) :
    firstBettiNumber X = ((2 * curveGenus B : ℕ) : ℕ∞) :=
  M.firstBettiNumber_eq_of_sphere h

example (h : M.HasClass c)
    (h₀ : algebraicDimension E M.Space = 0 →
      IsClassVII E M.Space ∨ IsK3Surface E M.Space ∨ IsComplexTorus E M.Space)
    (hb : algebraicDimension E M.Space = 2 →
      firstBettiNumber M.Space = ((2 * Module.finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) :
    c.PermitsAlgebraicDimension (algebraicDimension E X) ∧
      c.PermitsFirstBettiNumber (firstBettiNumber X) ∧
      c.PermitsCanonicalOrder (firstBettiNumber X) (canonicalOrder E M.Space) :=
  M.table_columns_of_cases h h₀ hb

example (h : M.HasClass .kodaira)
    (h₀ : algebraicDimension E M.Space = 0 →
      IsClassVII E M.Space ∨ IsK3Surface E M.Space ∨ IsComplexTorus E M.Space)
    (hb : algebraicDimension E M.Space = 2 →
      firstBettiNumber M.Space = ((2 * Module.finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) :
    algebraicDimension E X = 1 :=
  (M.table_columns_of_cases h h₀ hb).1

example (h : M.HasClass .generalType)
    (hb : algebraicDimension E M.Space = 2 →
      firstBettiNumber M.Space = ((2 * Module.finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) :
    ∃ q : ℕ, firstBettiNumber X = ((2 * q : ℕ) : ℕ∞) :=
  M.permitsFirstBettiNumber_of_periods h hb

example (h : M.HasClass .kodaira) :
    (firstBettiNumber X = 3 ∧ canonicalOrder E M.Space = 1) ∨
      (firstBettiNumber X = 1 ∧ (canonicalOrder E M.Space = 2 ∨
        canonicalOrder E M.Space = 3 ∨ canonicalOrder E M.Space = 4 ∨
        canonicalOrder E M.Space = 6)) :=
  M.permitsCanonicalOrder h

example (h : M.HasClass c) (hk : kodairaDimension E X = 0) (m : ℕ) :
    plurigenus E X m = if canonicalOrder E M.Space ∣ m then 1 else 0 :=
  (M.plurigenera_of_hasClass h hk).2.2 m

example (h : M.HasClass .enriques) (hn : M.steps ≠ 0) :
    canonicalOrder E X = 0 ∧ firstPluricanonicalDegree E X = 2 := by
  exact ⟨by rw [M.canonicalOrder_source_of_hasClass h]; simp [hn],
    (M.matches_of_hasClass h).2.2⟩

end

section
open scoped ENat
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X) {c : SurfaceClass}
example (h : M.HasClass c) :
    c.PermitsAlgebraicDimension (algebraicDimension E X) ∧
      c.PermitsFirstBettiNumber (firstBettiNumber X) ∧
      c.PermitsCanonicalOrder (firstBettiNumber X) (canonicalOrder E M.Space) :=
  M.table_columns h

example (h : M.HasClass .generalType) :
    ∃ q : ℕ, firstBettiNumber X = ((2 * q : ℕ) : ℕ∞) :=
  (M.table_columns h).2.1

example (h : M.HasClass .kodaira) : algebraicDimension E X = 1 :=
  (M.table_columns h).1
end

section
open TauCeti Module
open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X)

example (h : IsClassVII E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 ↔ bettiNumber X 2 = 0 :=
  h.eulerChar_eq_zero_iff

example (hb : firstBettiNumber X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (M.steps : ℤ) + 2 ≤ eulerChar X :=
  M.steps_add_two_le_eulerChar_of_firstBettiNumber_zero hb

example :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
    canonicalSquare X M.finrank + eulerChar X =
      canonicalSquare M.Space M.finrank + eulerChar M.Space :=
  M.canonicalSquare_add_eulerChar

example (ho : Odd (firstBettiNumber X).toNat) {ι : Type*} (L : LineCocycle E X ι)
    (hp : 0 < L.intersectionNumber M.finrank L →
      ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤ firstBettiNumber X) :
    L.intersectionNumber M.finrank L ≤ 0 :=
  L.self_nonpos_of_odd_of_periods ho hp

example (h : M.HasClass .properlyElliptic) :
    canonicalSquare X M.finrank = -(M.steps : ℤ) :=
  (M.canonicalSquare_zero_of_middle_class h (by simp) (by simp) (by simp) (by simp)).2

example (h : M.HasClass .generalType) : 0 < canonicalSquare M.Space M.finrank :=
  (M.canonicalSquare_pos_of_generalType h).1

example (h : HasTorusCover E X) (d : finrank ℂ E = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 :=
  h.eulerChar_eq_zero d

example (h : IsSecondaryKodairaSurface E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 :=
  h.eulerChar_eq_zero

example (h : M.HasClass .bielliptic) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = M.steps :=
  M.eulerChar_eq_steps_of_bundle_classes (Or.inr (Or.inl h))

end

section
open TauCeti Module
open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X) {c : SurfaceClass}

example {g : ℕ} (h : IsRuledSurface E X g) :
    (canonicalLine E X).rationalFirstChern ≠ 0 :=
  h.canonical_rationalFirstChern_ne_zero

example (d : finrank ℂ E = 2) (h : IsSecondaryKodairaSurface E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (canonicalLine E X).rationalFirstChern = 0 ∧ eulerChar X = 0 ∧ kodairaDimension E X ≤ 0 :=
  vanishing_of_zero_euler_cases d (.inr (.inr (.inl (.inr h))))

example (d : finrank ℂ E = 2) (hrows : ∀ M : MinimalModel E X, ∃ c, M.HasClass c) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (canonicalLine E X).rationalFirstChern = 0 ∧ eulerChar X = 0 ∧ kodairaDimension E X ≤ 0 ↔
    IsComplexTorus E X ∨ IsBiellipticSurface E X ∨ IsKodairaSurface E X ∨
      (IsClassVII E X ∧ bettiNumber X 2 = 0) :=
  zero_euler_iff_of_classes d hrows

example (d : finrank ℂ E = 2) (hrows : ∀ M : MinimalModel E X, ∃ c, M.HasClass c) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 ∧ kodairaDimension E X = 0 ↔
      IsComplexTorus E X ∨ IsBiellipticSurface E X ∨ IsKodairaSurface E X :=
  zero_euler_kodaira_zero_iff_of_classes d hrows

example (d : finrank ℂ E = 2) (hrows : ∀ M : MinimalModel E X, ∃ c, M.HasClass c) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (canonicalLine E X).rationalFirstChern = 0 ∧ eulerChar X = 0 ∧ kodairaDimension E X = ⊥ ↔
      IsClassVII E X ∧ bettiNumber X 2 = 0 :=
  zero_euler_kodaira_bot_iff_of_classes d hrows

example (hc : M.HasClass c) (hk : kodairaDimension E X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 ↔ IsMinimalSurface E X ∧ firstBettiNumber X ≠ 0 :=
  M.eulerChar_zero_iff_of_kodaira_zero_of_hasClass hc hk

example (hc : M.HasClass c) (he : letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
      eulerChar X = 0)
    (hk : kodairaDimension E X = 0) : 0 < canonicalOrder E X :=
  M.canonicalOrder_pos_of_euler_zero_of_hasClass hc he hk

end

section
open TauCeti Module LineCocycle CurveDivisor
open scoped TauCeti.ComplexManifold ENat RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B] {p : X → B}
  (M : MinimalModel E X)

example (h : IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (b : B) {ι : Type*} {L : LineCocycle E X ι}
    (hz : ((line (point b)).pullback h.1).intersectionNumber d L = 0) :
    ∃ D : LineCocycle ℂ B B, Nonempty ((D.pullback h.1).Iso L) :=
  h.exists_pullback_of_sphere_degree_zero d b hz

example (h : IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (b : B) {ι : Type*} (L : LineCocycle E X ι)
    (hd : ((line (point b)).pullback h.1).intersectionNumber d L = -1) (q : ℕ) :
    Subsingleton (L.cohomology q) :=
  h.subsingleton_cohomology_of_sphere_degree_neg_one d b L hd q

example (h : IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p) (d : finrank ℂ E = 2)
    {ι : Type*} (D : LineCocycle ℂ B ι) (q : ℕ) :
    D.cohomology q ≃ₗ[ℂ] (D.pullback h.1).cohomology q :=
  h.spherePullbackCohomology d D q

example (h : IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (b : B) :
    ∃ A : LineCocycle E X X, ((line (point b)).pullback h.1).intersectionNumber d A = 1 :=
  h.exists_line_of_sphere_degree_one d b

example (h : IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p) (d : finrank ℂ E = 2) :
    bettiNumber X 2 = 2 :=
  h.secondBettiNumber_eq_two_of_sphere d

example (h : IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p) (d : finrank ℂ E = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare X d = 8 * (1 - (curveGenus B : ℤ)) ∧
      eulerChar X = 4 * (1 - (curveGenus B : ℤ)) :=
  ⟨h.canonicalSquare_of_sphere d,h.eulerChar_of_sphere d⟩

example (h : IsRuledSurface E X 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare X h.1.dimension = 8 ∧ eulerChar X = 4 := by
  simpa using h.characteristic_numbers.2

example {g : ℕ} (h : IsRuledSurface E M.Space g) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    structureEulerChar E X = 1 - (g : ℤ) ∧
      (bettiNumber X 2).toNat = 2 + M.steps ∧
      canonicalSquare X M.finrank = 8 * (1 - (g : ℤ)) - (M.steps : ℤ) ∧
      eulerChar X = 4 * (1 - (g : ℤ)) + M.steps :=
  M.numbers_of_ruled_model h

example (h : M.HasClass .ruled) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare X M.finrank + eulerChar X = 12 * structureEulerChar E X :=
  M.canonicalSquare_add_eulerChar_of_ruled_class h

end

section
open TauCeti Module LineCocycle
open scoped TauCeti.ComplexManifold ENat

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (hm : IsRelativelyMinimal E p)

example [Nonempty X] {ι : Type} (L : LineCocycle E X ι) (V : ι → X → E)
    (d : finrank ℂ E = 2) (ht : L.IsTorsion)
    (hV : ∀ i x, x ∈ L.domain i → IsHolomorphicVectorFieldAt (V i) x)
    (hg : ∀ i j x, x ∈ L.domain i → x ∈ L.domain j →
      V j x = (L.factor i j x)⁻¹ • V i x)
    (hn : ∀ i x, x ∈ L.domain i → V i x ≠ 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 :=
  L.eulerChar_eq_zero_of_twisted_field V d ht hV hg hn

example [CompactSpace B] [ConnectedSpace B] [Nontrivial B] (D : f.PeriodData) :
    structureEulerChar E X = 0 ↔ (D.R.power 12).IsTrivial :=
  D.euler_eq_zero_iff_twelfth_power

example (hχ : structureEulerChar E X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 :=
  f.eulerChar_eq_zero_of_structureEulerChar_eq_zero hm hχ

example (hs : ∀ b, IsSmoothHypersurface ℂ E (p ⁻¹' {b})) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    structureEulerChar E X = 0 ∧ canonicalSquare X f.dimension = 0 ∧ eulerChar X = 0 :=
  f.numbers_of_smooth_supports hm hs

end

section
open TauCeti
open scoped TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X)

example (h : IsEllipticSurface E X) (hm : IsMinimalSurface E X)
    (hχ : structureEulerChar E X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 :=
  h.eulerChar_eq_zero_of_structureEulerChar_eq_zero hm hχ

example (h : M.HasClass .properlyElliptic) (hχ : structureEulerChar E X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare X M.finrank = -(M.steps : ℤ) ∧ eulerChar X = (M.steps : ℤ) :=
  M.numbers_of_properlyElliptic_class h hχ

end

section
open TauCeti Module LineCocycle ProjectivePlane
open scoped TauCeti.ComplexManifold RiemannSphere ProjectivePlane ENat

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (e : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)
  [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  (d : finrank ℂ E = 2) (u : E ≃L[ℂ] ℂ × ℂ)

example : (hyperplane.pullback e.contMDiff).intersectionNumber d
    (hyperplane.pullback e.contMDiff) = 1 :=
  hyperplane_square e d

example : commonZeros (coordinate e 1) (coordinate e 2) = {pencilCentre e} :=
  commonZeros_coordinate e

example (c : ℂ) : IsEmbeddedRationalCurve E (pencilLine e 1 c) :=
  embedded_pencilLine e 1 c

example : IsEmbeddedRationalCurve E (pencilLine e 0 0) :=
  embedded_pencilLine e 0 0

example : ∃ p : PointBlowup u (pencilCentre e) → RiemannSphere,
    IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p ∧
      Function.Bijective (p ∘ PointBlowup.exceptional u (pencilCentre e)) :=
  exists_pointBlowup_ruling e u

example : letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,ℂ × ℂ)) ProjectivePlane
          canonicalSquare ProjectivePlane surface.dimension = 9 ∧ eulerChar ProjectivePlane = 3 :=
  ProjectivePlane.characteristic_numbers.2.2.2

example : letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
          bettiNumber X 2 = 1 ∧ structureEulerChar E X = 1 ∧
            canonicalSquare X d = 9 ∧ eulerChar X = 3 :=
  (characteristic_numbers_of_plane e d).2

example (h : IsRationalSurface E X) : algebraicDimension E X = 2 :=
  h.algebraicDimension_eq_two

example (M : MinimalModel E X) (h : Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) ∨ IsRuledSurface E M.Space 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    structureEulerChar E X = 1 ∧
      (((bettiNumber X 2).toNat = 1 + M.steps ∧
        canonicalSquare X M.finrank = 9 - (M.steps : ℤ) ∧ eulerChar X = 3 + (M.steps : ℤ)) ∨
       ((bettiNumber X 2).toNat = 2 + M.steps ∧
        canonicalSquare X M.finrank = 8 - (M.steps : ℤ) ∧ eulerChar X = 4 + (M.steps : ℤ))) :=
  M.numbers_of_plane_or_rational_model h

example (M : MinimalModel E X) (h : Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) ∨ IsRuledSurface E M.Space 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare X M.finrank + eulerChar X = 12 * structureEulerChar E X :=
  M.canonicalSquare_add_eulerChar_of_plane_or_rational_model h

end

section
open scoped ProjectivePlane TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X] (M : MinimalModel E X)

example (h : IsRationalSurface E X) :
    Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) ∨ IsRuledSurface E M.Space 0 :=
  M.plane_or_ruling_of_rational_surface h

example (h : M.HasClass .rational) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare X M.finrank + eulerChar X = 12 * structureEulerChar E X :=
  M.canonicalSquare_add_eulerChar_of_rational_class h

example (h : M.HasClass .rational) (hm : M.steps = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare X M.finrank = 9 ∨ canonicalSquare X M.finrank = 8 := by
  rcases (M.numbers_of_rational_class h).2 with hp | hr
  · left
    simpa only [hm, Nat.cast_zero, sub_zero] using hp.2.1
  · right
    simpa only [hm, Nat.cast_zero, sub_zero] using hr.2.1

end


section
open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

example {ι : Type} (L : LineCocycle E X ι) (d : finrank ℂ E = 2)
    (h : Odd (firstBettiNumber X).toNat) :
    L.intersectionNumber d L ≤ 0 :=
  L.self_nonpos_of_odd h

example (h : IsClassVII E X) : canonicalSquare X h.1.dimension ≤ 0 :=
  h.canonicalSquare_nonpos

example (M : MinimalModel E X) (h : M.HasClass .classVII) :
    canonicalSquare X M.finrank ≤ -(M.steps : ℤ) :=
  M.canonicalSquare_le_neg_steps_of_classVII h

example (d : finrank ℂ E = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (canonicalLine E X).rationalFirstChern = 0 ∧ eulerChar X = 0 ∧ kodairaDimension E X ≤ 0 ↔
    IsComplexTorus E X ∨ IsBiellipticSurface E X ∨ IsKodairaSurface E X ∨
      (IsClassVII E X ∧ bettiNumber X 2 = 0) :=
  zero_euler_iff d

example (d : finrank ℂ E = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 ∧ kodairaDimension E X = 0 ↔
    IsComplexTorus E X ∨ IsBiellipticSurface E X ∨ IsKodairaSurface E X :=
  zero_euler_kodaira_zero_iff d

example (d : finrank ℂ E = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (canonicalLine E X).rationalFirstChern = 0 ∧ eulerChar X = 0 ∧ kodairaDimension E X = ⊥ ↔
    IsClassVII E X ∧ bettiNumber X 2 = 0 :=
  zero_euler_kodaira_bot_iff d

example (d : finrank ℂ E = 2) (hk : kodairaDimension E X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 ↔ IsMinimalSurface E X ∧ firstBettiNumber X ≠ 0 :=
  eulerChar_zero_iff_of_kodaira_zero d hk
end


section
open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) [Nontrivial B]
  (S : Set B) [Fintype S] {ι : Type*} (R : LineCocycle ℂ B ι)
  (hm : IsRelativelyMinimal E p)

example {J : Type} [Fintype J] {κ : J → Type} (L : ∀ j, LineCocycle E X (κ j))
    (m : J → ℕ) :
    (weightedTensor L m).intersectionNumber f.dimension (R.pullback f.holomorphic) =
      ∑ j, (m j : ℤ) * (L j).intersectionNumber f.dimension (R.pullback f.holomorphic) :=
  intersectionNumber_weightedTensor_left f.dimension L m _

example (b : B) : (fibreExcessLine f.holomorphic f.surjective b).intersectionNumber
    f.dimension (fibreExcessLine f.holomorphic f.surjective b) ≤ 0 :=
  fibreExcess_square_nonpos f.holomorphic f.surjective b f.dimension

example : (f.saturatedVerticalLine S R).intersectionNumber f.dimension
      ((f.saturatedVerticalLine S R).homLine ((canonicalLine E X).power (-1 : ℤ))) =
    -(verticalExcessLine f.holomorphic f.surjective S).intersectionNumber f.dimension
      (verticalExcessLine f.holomorphic f.surjective S) :=
  f.vertical_pairing S R hm

example : 0 ≤ (f.saturatedVerticalLine S R).intersectionNumber f.dimension
      ((f.saturatedVerticalLine S R).homLine ((canonicalLine E X).power (-1 : ℤ))) :=
  f.vertical_pairing_nonneg S R hm

example : (f.saturatedVerticalLine S R).intersectionNumber f.dimension
      ((f.saturatedVerticalLine S R).homLine ((canonicalLine E X).power (-1 : ℤ))) = 0 ↔
      ∀ x, (verticalExcessSection f.holomorphic f.surjective S).val x ≠ 0 :=
  f.vertical_pairing_eq_zero_iff S R hm

end

section
open Module LineCocycle IsManifold

variable {E X J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [DecidableEq J] (s : Finset J) (c : J → X → ℂ) (n : J → ℕ) (x : X)

example (y : X) (hy : y ∈ (chartAt E x).source)
    (hc : ∀ i ∈ s, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (c i) y) :
    chartDifferential E ℂ (fun z ↦ ∏ i ∈ s, c i z ^ (n i + 1)) x y =
    (∏ i ∈ s, c i y ^ n i) • reducedProductDifferential s c n x y :=
  chartDifferential_reducedProduct n hy hc

example (e : E ≃ₗ[ℂ] ℂ × ℂ) (a h : X → ℂ) (k : ℕ) (i : J)
    (hi : i ∈ s) (hz : c i x = 0) (ho : ∀ j ∈ s, j ≠ i → c j x ≠ 0)
    (hd : Function.Surjective (modelDifferential E ℂ (c i) x)) (ha : a x ≠ 0) (hh : h x ≠ 0) :
    reducedSurfaceVector s c n e a h k x x ≠ 0 :=
  reducedSurfaceVector_ne_zero n e hi hz ho hd ha hh k

end

section
open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type*} {L : LineCocycle E X ι} {s : L.sections}
  (D : IsCompactDivisor s) [Fintype ↥(divisorComponents s)]

example (x : X) (hx : x ∈ hypersurfaceRegularLocus E {y | s.val y = 0}) :
    ∃ i, D.componentEquation x i x = 0 ∧ (∀ j, j ≠ i → D.componentEquation x j x ≠ 0) ∧
      Function.Surjective (modelDifferential E ℂ (D.componentEquation x i) x) :=
  D.exists_simple_componentEquation hx

end

section
open Filter LineCocycle
open scoped Topology

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Function.Surjective p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (hU : IsPrimitiveCorrection hp hs U) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (S : Set B) [Fintype S]
  (hr : ∀ b, b ∉ S → ∀ y, p y = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p y))

example {x : X} {i : κ} (hi : p x ∈ R.domain i) :
    let A := verticalExcessLine hp hs S
    ∃ W : X → E, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ W x ∧
      ((p x ∈ S → x ∈ hypersurfaceRegularLocus E (p ⁻¹' {p x})) → W x ≠ 0) ∧
      ∀ᶠ y in 𝓝 x, U.val y ≠ 0 →
        A.coeff (verticalExcessSection hp hs S).val (A.indexAt x) y • W y =
          chartVelocity (verticalField hp hs R U hU e i) x y :=
  exists_verticalExcess_extension hp hs R U hU e S hr hi

end

section
open Module LineCocycle IsManifold Filter Function
open scoped Topology

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (L : LineCocycle E X ι) {D : Set X}
  [FiniteDimensional ℂ E]

example (hD : Dense D) (Z : X → E)
    (h : ∀ x, ∃ W : X → E, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ W x ∧ W x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, y ∈ D →
        W y = L.factor (L.indexAt x) (L.indexAt y) y • chartVelocity Z x y) :
    ∃ V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y, (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      (∀ x, V x ≠ 0) ∧ (∀ x ∈ D, V x = Z x) :=
  L.exists_tangent_map_of_chart_extensions hD Z (fun _ w ↦ w ≠ 0) h

end

section
open Module LineCocycle IsManifold Filter Function
open scoped Topology

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (hm : IsRelativelyMinimal E p)

example [Nontrivial B] (S : Set B) [Fintype S] :
    {x | p x ∈ S ∧ x ∉ hypersurfaceRegularLocus E (p ⁻¹' {p x})}.Finite :=
  finite_singular_fibre_supports f.holomorphic f.surjective S f.dimension

example : ∃ (ι : Type) (L : LineCocycle E X ι) (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y),
      (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      {x | V x = 0}.Finite ∧
      0 ≤ L.intersectionNumber f.dimension (L.homLine ((canonicalLine E X).power (-1 : ℤ))) ∧
      (structureEulerChar E X = 0 ↔
        L.intersectionNumber f.dimension (L.homLine ((canonicalLine E X).power (-1 : ℤ))) = 0 ∧
        ∀ x, V x ≠ 0) :=
  f.exists_vertical_euler_test hm

example (hχ : 0 < structureEulerChar E X) :
    ∃ (ι : Type) (L : LineCocycle E X ι) (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y),
      (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      {x | V x = 0}.Finite ∧
      (0 < L.intersectionNumber f.dimension (L.homLine ((canonicalLine E X).power (-1 : ℤ))) ∨
        ∃ x, V x = 0) := by
  obtain ⟨ι,L,V,hV,hf,hp,he⟩ := f.exists_vertical_euler_test hm
  refine ⟨ι,L,V,hV,hf,or_iff_not_imp_left.mpr fun h ↦ ?_⟩
  by_contra hn
  exact hχ.ne' (he.mpr ⟨le_antisymm (not_lt.mp h) hp,fun x hx ↦ hn ⟨x,hx⟩⟩)

end

section
open Module TauCeti CanonicalRoot
open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {n : ℕ} {s : canonicalPower E X n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (a : CanonicalRoot s hn hs)

example (M : MinimalModel E X) {c : SurfaceClass} (hc : M.HasClass c) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
    IsK3Surface E M.Space ↔ canonicalOrder E M.Space = 1 ∧ eulerChar M.Space ≠ 0 :=
  M.k3_iff_of_hasClass hc

example (M : MinimalModel E X) {c : SurfaceClass} (hc : M.HasClass c) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
    IsEnriquesSurface E M.Space ↔ canonicalOrder E M.Space = 2 ∧ eulerChar M.Space ≠ 0 :=
  M.enriques_iff_of_hasClass hc

example (h : IsEnriquesSurface E X) :
    ∃ (s : canonicalPower E X (2 : ℕ)) (hs : ∀ x, s.val x ≠ 0),
      Nonempty (CanonicalRoot s (by decide : 0 < 2) hs) :=
  h.exists_double_root

example (h : IsEnriquesSurface E X)
    {s₁₂ : canonicalPower E X (12 : ℕ)} {h₁₂ : ∀ x, s₁₂.val x ≠ 0}
    (b : CanonicalRoot s₁₂ (by decide : 0 < 12) h₁₂) (x : X) :
    Nat.card {y : component b // componentBase b y = x} = 2 :=
  b.card_fibre_enriques h x

example (h : IsEnriquesSurface E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (component a)
    eulerChar (component a) = 24 ↔ bettiNumber X 2 = 10 :=
  (a.eulerChar_component_eq_twentyFour_iff h).trans h.eulerChar_eq_twelve_iff

example (h : IsEnriquesSurface E X)
    (hrows : ∀ M : MinimalModel E (component a), ∃ c, M.HasClass c) :
    IsK3Surface E (component a) ∧
      bettiNumber (component a) 2 = 2 * bettiNumber X 2 + 2 := by
  have hk := a.k3_component_of_classes h hrows
  exact ⟨hk,a.secondBetti_component_of_k3 h hk⟩

example (h : IsK3Surface E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 24 ↔ bettiNumber X 2 = 22 :=
  h.eulerChar_eq_twentyFour_iff

end

section
open TauCeti Module Function Singular LineCocycle

open scoped TauCeti.ComplexManifold

variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  [T2Space X] [T2Space Y] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  (hE : finrank ℂ E = 2) (hF : finrank ℂ F = 2)
  [CompactSpace X] [CompactSpace Y]
  {ι κ : Type*} {p : X → Y}
  (L : LineCocycle F Y ι) (P : LineCocycle F Y κ)

example (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y) :
    (L.pullback φ.contMDiff).intersectionNumber hE (P.pullback φ.contMDiff) =
      L.intersectionNumber hF P :=
  intersectionNumber_pullback_diffeomorph hE hF φ L P

example (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y) :
    canonicalSquare X hE = canonicalSquare Y hF :=
  canonicalSquare_diffeomorph hE hF φ

example (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y) :
    ((canonicalLine F Y).pullback φ.contMDiff).Iso (canonicalLine E X) :=
  jacobianIsoOfEquiv (LinearEquiv.ofFinrankEq _ _ (hF.trans hE.symm)) φ.isLocalDiffeomorph

example (e : F ≃ₗ[ℂ] E) (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p) (m : ℤ) :
    (((canonicalLine F Y).power m).pullback hp.contMDiff).Iso ((canonicalLine E X).power m) :=
  (jacobianIsoOfEquiv e hp).power m

variable [ConnectedSpace Y]

example (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p) {y : Y} (hy : (p ⁻¹' {y}).Finite)
    (hd : ∀ x, p x = y → Bijective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) p x)) :
    (L.pullback hp).intersectionNumber hE (P.pullback hp) =
      (p ⁻¹' {y}).ncard * L.intersectionNumber hF P :=
  intersectionNumber_pullback_of_regular_fibre hE hF hp hy hd L P

example (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
    (hc : ∀ y, Nat.card {x : X // p x = y} = 2) :
    (L.pullback hp.contMDiff).intersectionNumber hE (P.pullback hp.contMDiff) =
      2 * L.intersectionNumber hF P := by
  simpa using intersectionNumber_pullback_of_localDiffeomorph hE hF hp (by decide : 0 < 2) hc L P

example (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
    {n : ℕ} (hn : 0 < n) (hc : ∀ y, Nat.card {x : X // p x = y} = n) :
    canonicalSquare X hE = n * canonicalSquare Y hF :=
  canonicalSquare_of_localDiffeomorph hE hF hp hn hc

end

section TwistedEuler

open scoped TauCeti.ComplexManifold ENat

variable {E X B ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] (L : LineCocycle E X ι) (d : finrank ℂ E = 2)
  (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y) (hv : SurfaceIndex.HolomorphicField L V)

include hv in
example (hf : {y | V y = 0}.Finite) {x : X} (hx : V x = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    L.intersectionNumber d (L.homLine ((canonicalLine E X).power (-1 : ℤ))) < eulerChar X := by
  obtain ⟨hle,heq⟩ := L.twisted_euler_bound d V hv hf
  exact lt_of_le_of_ne hle (fun h ↦ heq.mp h x hx)

include hv in
example (hn : ∀ x, V x ≠ 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = -L.intersectionNumber d (canonicalLine E X) - L.intersectionNumber d L := by
  have hf : {y | V y = 0}.Finite := Set.finite_empty.subset fun y hy ↦ False.elim (hn y hy)
  have he := ((L.twisted_euler_bound d V hv hf).2.mpr hn).symm
  rwa [LineCocycle.intersectionNumber_homLine_right, LineCocycle.intersectionNumber_power_right,
    neg_one_mul] at he

variable [ConnectedSpace X] [TopologicalSpace B] [ChartedSpace ℂ B] [T2Space B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : X → B}

example (f : IsEllipticFibration E p) (hm : IsRelativelyMinimal E p) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 ≤ eulerChar X :=
  (f.eulerChar_nonneg_and_eq_zero_iff hm).1

example (f : IsEllipticFibration E p) (hm : IsRelativelyMinimal E p)
    (b : B) (h : ¬ IsSmoothHypersurface ℂ E (p ⁻¹' {b})) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 < eulerChar X :=
  (f.eulerChar_pos_iff_singular_support hm).2 ⟨b,h⟩

example (M : MinimalModel E X) (h : M.HasClass .properlyElliptic)
    (he : structureEulerChar E X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = (M.steps : ℤ) :=
  (M.eulerChar_of_properlyElliptic_class h).2.mpr he

example (M : MinimalModel E X) (hk : IsK3Surface E M.Space) :
    canonicalOrder E M.Space = 1 :=
  (M.k3_iff.mp hk).1

example (M : MinimalModel E X) (he : IsEnriquesSurface E M.Space) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
    eulerChar M.Space ≠ 0 :=
  (M.enriques_iff.mp he).2

example (h : IsEnriquesSurface E X)
    {n : ℕ} {s : canonicalPower E X n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
    (a : CanonicalRoot s hn hs) (hk : bettiNumber (CanonicalRoot.component a) 2 = 22) :
    bettiNumber X 2 = 10 := by
  rw [a.secondBetti_component_enriques h] at hk
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  rw [← ENat.natCast_toNat (bettiNumber_ne_top_of_finiteCW X 2)] at hk ⊢
  have hk' : 2 * (bettiNumber X 2).toNat + 2 = 22 := by exact_mod_cast hk
  exact_mod_cast (show (bettiNumber X 2).toNat = 10 by omega)

example (h : IsEnriquesSurface E X) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (π : Y → X),
      IsK3Surface E Y ∧ IsCoveringMap π ∧ ∀ x, Nat.card {y : Y // π y = x} = 2 := by
  obtain ⟨Y,t,c,m,π,hk,hc,_,_,hd⟩ := h.exists_k3_double_cover
  exact ⟨Y,t,c,m,π,hk,hc,hd⟩

end TwistedEuler

section
open TauCeti Module LineCocycle

open scoped TauCeti.ComplexManifold

variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  [T2Space X] [T2Space Y] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  (hE : finrank ℂ E = 2) (hF : finrank ℂ F = 2)
  [CompactSpace X] [CompactSpace Y]
  {p : X → Y}

example (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y) (e : F ≃ₗ[ℂ] E)
    (s : canonicalPower F Y (-1)) (x : X) :
    (canonicalPowerEquivOfDiffeomorph φ e (-1) s).val x =
      LinearMap.det (e.toLinearMap.comp (modelDifferential E F φ x)) ^ (-1 : ℤ) * s.val (φ x) :=
  canonicalPowerEquivOfDiffeomorph_apply φ e _ s x

example (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y) {ι : Type*} (L : LineCocycle F Y ι) :
    orderOf (L.pullback φ.contMDiff).picardClass = orderOf L.picardClass ∧
      (L.pullback φ.contMDiff).holomorphicEulerChar = L.holomorphicEulerChar :=
  ⟨L.orderOf_pullback_diffeomorph φ, L.holomorphicEulerChar_pullback_diffeomorph φ⟩

example (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,F)) Y
    canonicalSquare X hE + eulerChar X = 12 * structureEulerChar E X ↔
      canonicalSquare Y hF + eulerChar Y = 12 * structureEulerChar F Y :=
  noether_eq_iff_of_diffeomorph hE hF φ

example (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p) (hc : ∀ y, Nat.card {x : X // p x = y} = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,F)) Y
    eulerChar X = 2 * eulerChar Y := by
  simpa using eulerChar_of_localDiffeomorph hp (by decide : 0 < 2) hc

variable [ConnectedSpace X] [ConnectedSpace Y]

example (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y) :
    canonicalOrder E X = canonicalOrder F Y ∧
      (∀ m, plurigenus E X m = plurigenus F Y m) ∧ kodairaDimension E X = kodairaDimension F Y :=
  ⟨canonicalOrder_diffeomorph φ, plurigenus_diffeomorph φ, kodairaDimension_diffeomorph φ⟩

example (h : ∀ n, plurigenus E X (2 * n) ≤ plurigenus F Y (12 * n)) :
    kodairaDimension E X ≤ kodairaDimension F Y :=
  kodairaDimension_le_of_plurigenus_le_multiples (by decide : 0 < 2) (by decide : 0 < 12) h

example (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p) :
    kodairaDimension E X = kodairaDimension F Y :=
  kodairaDimension_of_localDiffeomorph_models hp

example (M : MinimalModel E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
    canonicalSquare X M.finrank + eulerChar X = 12 * structureEulerChar E X ↔
      canonicalSquare M.Space M.finrank + eulerChar M.Space = 12 * structureEulerChar E M.Space :=
  M.noether_eq_iff

end

section
open TauCeti Module LineCocycle
open scoped TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X]
  {ι : Type*} {L : LineCocycle E X ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (d : finrank ℂ E = 2)
  [ConnectedSpace X]

example (ha : algebraicDimension E X = 2) :
    structureEulerChar E (L.Root s hn hs) = n * structureEulerChar E X :=
  Root.structureEulerChar_eq_mul_of_algebraicDimension_two d ha

example (ha : algebraicDimension E X = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (L.Root s hn hs)
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare (L.Root s hn hs) d + eulerChar (L.Root s hn hs) =
        12 * structureEulerChar E (L.Root s hn hs) ↔
      canonicalSquare X d + eulerChar X = 12 * structureEulerChar E X :=
  Root.noether_eq_iff_of_algebraicDimension_two d ha

example (hL : L.firstChern = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (L.Root s hn hs)
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare (L.Root s hn hs) d + eulerChar (L.Root s hn hs) =
        12 * structureEulerChar E (L.Root s hn hs) ↔
      canonicalSquare X d + eulerChar X = 12 * structureEulerChar E X :=
  Root.noether_eq_iff_of_firstChern_eq_zero d hL

end

section
open LineCocycle Module CurveDivisor Function

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type*} {L : LineCocycle E X ι} {s : L.sections}
  (D : IsCompactDivisor s) [Fintype ↥(divisorComponents s)]

example (i : ↥(divisorComponents s)) (hi : D.weight i = 3) :
    D.ramificationWeight i = 2 := by
  have := D.ramificationWeight_succ i
  omega

example (h : D.multiplicity = 1) (i : ↥(divisorComponents s)) :
    D.ramificationWeight i = D.primitiveExcess i := by
  rw [D.ramificationWeight_eq (by omega),h]
  simp

end

section
open LineCocycle Module CurveDivisor Function

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p) (S : Set B) [Fintype S]
  [T2Space X] [CompactSpace B] [ConnectedSpace B] (d : finrank ℂ E = 2)
  (hK : (canonicalLine E X).IsNefOnCurves d)

example (b : B) : (fibreRamificationLine hp hs b).intersectionNumber d (fibreRamificationLine hp hs b) ≤ 0 :=
  fibreRamification_square_nonpos hp hs b d

example (x : X) (hx : p x ∉ S) : (verticalRamificationSection hp hs S).val x ≠ 0 :=
  verticalRamificationSection_ne_zero hp hs S hx

example (b : B) (hc : IsConnected (p ⁻¹' {b}))
    (hk : (canonicalLine E X).intersectionNumber d ((line (point b)).pullback hp) ≠ 0)
    (x : X) (hx : (fibreRamificationSection hp hs b).val x = 0) :
    0 < (canonicalLine E X).intersectionNumber d (fibreRamificationLine hp hs b) -
      (fibreRamificationLine hp hs b).intersectionNumber d (fibreRamificationLine hp hs b) := by
  exact (fibreRamification_nonneg hp hs d hK b).lt_of_ne
    fun h ↦ (fibreRamification_eq_zero_iff hp hs d hK b hc hk).mp h.symm x hx

example (b : B) :
    let T := relativeTangentLine hp hs S
    (2 * (curveGenus B : ℤ) - 2) *
      (canonicalLine E X).intersectionNumber d ((line (point b)).pullback hp) ≤
      T.intersectionNumber d (T.homLine ((canonicalLine E X).power (-1 : ℤ))) :=
  relativeTangent_pairing_ge hp hs S d hK b

example (b : B) (hb : curveGenus B = 2)
    (hf : arithmeticGenus (fibreDivisorSection hp b) = 3) :
    let T := relativeTangentLine hp hs S
    8 ≤ T.intersectionNumber d (T.homLine ((canonicalLine E X).power (-1 : ℤ))) := by
  have h := relativeTangent_pairing_ge_genera hp hs S d hK b
  rw [hb, hf] at h
  exact h

example (b : B) (hb : curveGenus B = 1) (hc : ∀ b, IsConnected (p ⁻¹' {b}))
    (hk : ∀ b, (canonicalLine E X).intersectionNumber d ((line (point b)).pullback hp) ≠ 0) :
    let T := relativeTangentLine hp hs S
    T.intersectionNumber d (T.homLine ((canonicalLine E X).power (-1 : ℤ))) = 0 ↔
      ∀ x, (verticalRamificationSection hp hs S).val x ≠ 0 := by
  have h := relativeTangent_pairing_eq_iff hp hs S d hK b hc hk
  rw [hb] at h
  norm_num at h
  exact h

end

section
open Module Function IsManifold LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p) (S : Set B) [Fintype S]
  [T2Space X] (hS : S = p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)}) (d : finrank ℂ E = 2)
  (e : E ≃ₗ[ℂ] ℂ × ℂ)

include hs in
example (x : X) :
    let R := fibreRamificationLine hp hs (p x)
    ∃ W : X → E, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ W x ∧
      R.coeff (fibreRamificationSection hp hs (p x)).val (R.indexAt x) x • W x =
        surfaceVector e (modelDifferential E ℂ p x) := by
  obtain ⟨W,hW,_,he⟩ := exists_fibreRamification_cancellation hp hs e x
  exact ⟨W,hW,he.self_of_nhds.trans (relativeDifferential_self hp e x)⟩

include hS e in
example :
    let L := relativeTangentLine hp hs S
    ∃ V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y, (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      ∀ x, (verticalRamificationSection hp hs S).val x • (V x : E) =
        surfaceVector e (modelDifferential E ℂ p x) := by
  obtain ⟨V,hV,_,he⟩ := exists_relativeTangent_map hp hs S e hS
  exact ⟨V,hV,he⟩

include hS d in
example (h : ∀ x, (verticalRamificationSection hp hs S).val x ≠ 0) :
    {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)}.Finite := by
  obtain ⟨V,_,hf,he,_⟩ := exists_relativeTangent_finite_zeros hp hs S hS d
  exact hf.subset fun x hx ↦ Classical.byContradiction fun hv ↦ hx ((he x).mpr ⟨h x,hv⟩)

include hS d in
example (x : X) (hx : (verticalRamificationSection hp hs S).val x = 0) :
    ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) := by
  obtain ⟨_,_,_,he,_⟩ := exists_relativeTangent_finite_zeros hp hs S hS d
  exact fun h ↦ ((he x).mp h).1 hx

end

section
open Module Function IsManifold LineCocycle CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p)
  [T2Space X] [CompactSpace B] [ConnectedSpace B]
  (hm : IsMinimalSurface E X) (h : IsSurfaceOfGeneralType E X)
  (b : B) (d : finrank ℂ E = 2) (hK : (canonicalLine E X).IsNefOnCurves d)

include hs hK in
example :
    ∃ (ι : Type) (L : LineCocycle E X ι) (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y),
      (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      {x | V x = 0}.Finite ∧
      (2 * (curveGenus B : ℤ) - 2) * (2 * arithmeticGenus (fibreDivisorSection hp b) - 2) ≤
        L.intersectionNumber d (L.homLine ((canonicalLine E X).power (-1 : ℤ))) := by
  obtain ⟨ι,L,V,hV,hf,hle,_⟩ := exists_relativeTangent_euler_test hp hs d hK b
  exact ⟨ι,L,V,hV,hf,hle⟩

include hp hs h

example (hg : 2 ≤ curveGenus B) :
    ∃ (ι : Type) (L : LineCocycle E X ι) (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y),
      (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      {x | V x = 0}.Finite ∧
      4 ≤ L.intersectionNumber hm.dimension (L.homLine ((canonicalLine E X).power (-1 : ℤ))) := by
  obtain ⟨ι,L,V,hV,hf,hle,_⟩ := hm.exists_generalType_fibration_test hp hs h (by omega)
  exact ⟨ι,L,V,hV,hf,by omega⟩

example (hg : curveGenus B = 1) (hc : ∀ b, IsConnected (p ⁻¹' {b})) :
    ∃ (ι : Type) (L : LineCocycle E X ι) (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y),
      (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      {x | V x = 0}.Finite ∧
      0 ≤ L.intersectionNumber hm.dimension (L.homLine ((canonicalLine E X).power (-1 : ℤ))) ∧
      ((L.intersectionNumber hm.dimension (L.homLine ((canonicalLine E X).power (-1 : ℤ))) = 0 ∧ ∀ x, V x ≠ 0) ↔
        ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) := by
  obtain ⟨ι,L,V,hV,hf,hle,he⟩ := hm.exists_generalType_fibration_test hp hs h (by omega)
  exact ⟨ι,L,V,hV,hf,by omega,he hc hg⟩

end

section
open Module Function IsManifold LineCocycle holomorphicOneForms

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type} {D : LineCocycle E X ι} {s : D.sections}
  {α β : holomorphicOneForms E X}
  (b : Basis (Fin 2) ℂ E) (d : finrank ℂ E = 2)

example (h : DividesForm s α) (hx : Dense {x | s.val x ≠ 0}) :
    DividesSection (K := (canonicalLine E X).power 1) s (wedge b α β) :=
  h.divides_wedge hx b β

example (h : DividesForm s α) {x : X} (hx : s.val x = 0) : α.val x = 0 :=
  h.zero x hx

example (e : E ≃ₗ[ℂ] ℂ × ℂ) (h : DividesForm s α) (hx : Dense {x | s.val x ≠ 0}) :
    ∃ V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y, ∀ x : X, s.val x • (V x : E) = surfaceVector e (α.val x).toLinearMap := by
  obtain ⟨V,_,hv⟩ := h.exists_tangent_map e hx
  exact ⟨V,hv⟩

example {V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y}
    (hV : (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ D.factor (D.indexAt x) (D.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x)) :
    IsAnalyticSubset E {x | V x = 0} :=
  D.isAnalyticSubset_tangent_map hV

variable [T2Space X]

example (T : IsCompactDivisor s) {Z : Set X} (hZ : IsAnalyticSubset E Z)
    (hs : Z ⊆ {x | s.val x = 0}) (hn : ∀ C : ↥(divisorComponents s), ¬ C.val ⊆ Z) :
    Z.Finite :=
  T.finite_analytic_subset d hZ hs hn

example (e : E ≃ₗ[ℂ] ℂ × ℂ) (T : IsCompactDivisor (L := (canonicalLine E X).power 1) (wedge b α β)) :
    ∃ (ι : Type) (D : LineCocycle E X ι) (s : D.sections), Dense {x | s.val x ≠ 0} ∧
      DividesForm s α ∧
      let L := ((canonicalLine E X).power (-1 : ℤ)).tensor D
      ∃ V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y, (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
        {x | V x = 0}.Finite ∧ ∀ x : X, s.val x • (V x : E) = surfaceVector e (α.val x).toLinearMap :=
  exists_saturated_map e d T

variable [CompactSpace X] [ConnectedSpace X]

example (h : wedge b α β ≠ 0) :
    ∃ (ι : Type) (D : LineCocycle E X ι) (s : D.sections), s ≠ 0 ∧
      (∀ x, s.val x = 0 → α.val x = 0) ∧
      DividesSection (K := (canonicalLine E X).power 1) s (wedge b α β) ∧
      let L := ((canonicalLine E X).power (-1 : ℤ)).tensor D
      ∃ V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y, (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
        {x | V x = 0}.Finite ∧
        L.intersectionNumber d (L.homLine ((canonicalLine E X).power (-1 : ℤ))) =
          (canonicalLine E X).intersectionNumber d D - D.intersectionNumber d D ∧
        ∀ x, α.val x = 0 ↔ s.val x = 0 ∨ V x = 0 :=
  exists_divisor_tangent_map d b h

example (h : wedge b α β ≠ 0) :
    ∃ (ι : Type) (D : LineCocycle E X ι) (s : D.sections), s ≠ 0 ∧
      ∃ Z : Set X, Z.Finite ∧ {x | α.val x = 0} = {x | s.val x = 0} ∪ Z := by
  obtain ⟨ι,D,s,hs,_,_,V,_,hf,_,hz⟩ := exists_divisor_tangent_map d b h
  exact ⟨ι,D,s,hs,_,hf,Set.ext hz⟩

end

section
open Module Function IsManifold holomorphicOneForms
open scoped ENat

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {α β : holomorphicOneForms E X} (e : Basis (Fin 2) ℂ E)

example (h : wedge e α β ≠ 0) (hK : ¬ ((canonicalLine E X).power 1).IsTrivial) :
    ∃ (a b : ℂ) (γ : holomorphicOneForms E X),
      (∃ x, (a • α + b • β).val x = 0) ∧ wedge e (a • α + b • β) γ ≠ 0 :=
  exists_zero_combination e h hK

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]

example (h : IsSurfaceOfGeneralType E X) :
    ¬ ((canonicalLine E X).power 12).IsTrivial :=
  h.not_isTrivial_canonical_power (m := 12) (by decide)

example (h : IsSurfaceOfGeneralType E X) {q : ℕ} (hq : finrank ℂ (holomorphicCohomology E X 1) = q) (i : Fin q)
    (hb : ((2 * q : ℕ) : ℕ∞) ≤ firstBettiNumber X) :
    (∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (p : X → C), ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p ∧
      Surjective p ∧ IsOpenMap p ∧ (∀ c, IsConnected (p ⁻¹' {c})) ∧ curveGenus C = q) ∨
    ∃ (P : Basis (Fin (2 * q)) ℝ (Fin q → ℂ))
        (D : LatticePrimitives E X (Submodule.span ℤ (range P))), LinearIndependent ℂ D.forms ∧
        ∃ (j : Fin q) (a b : ℂ) (γ : holomorphicOneForms E X),
          (∃ x, (a • D.forms i + b • D.forms j).val x = 0) ∧
          holomorphicOneForms.wedge e (a • D.forms i + b • D.forms j) γ ≠ 0 :=
  h.period_alternative e hq i hb

end

section
open Module Function IsManifold

variable {E X J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {L : Submodule ℤ (J → ℂ)}
  (D : LatticePrimitives E X L)
  [Fintype J] [DiscreteTopology L]
  [FiniteDimensional ℂ E] [T2Space X] [ConnectedSpace X] [CompactSpace X]
  [IsZLattice ℝ L]

example (e : Basis (Fin 2) ℂ E) (hi : LinearIndependent ℂ D.forms)
    (i : J) (hz : ∀ j, holomorphicOneForms.wedge e (D.forms i) (D.forms j) = 0) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (q : X → C), ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q ∧
      Surjective q ∧ IsOpenMap q ∧ (∀ c, IsConnected (q ⁻¹' {c})) ∧
      Fintype.card J ≤ curveGenus C ∧ ∃ A : LatticePrimitives ℂ C L,
        A.periodMap ∘ q = D.periodMap ∧ LinearIndependent ℂ A.forms :=
  D.exists_period_curve_of_wedge_zero e hi i hz

example (e : Basis (Fin 2) ℂ E) (hi : LinearIndependent ℂ D.forms)
    (i : J) (hz : ∀ j, holomorphicOneForms.wedge e (D.forms i) (D.forms j) = 0)
    (hm : IsMinimalSurface E X) (h : IsSurfaceOfGeneralType E X) :
    ∃ (ι : Type) (T : LineCocycle E X ι) (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y),
      (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ T.factor (T.indexAt x) (T.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      {x | V x = 0}.Finite ∧
      4 * (Fintype.card J : ℤ) - 4 ≤ T.intersectionNumber hm.dimension (T.homLine ((canonicalLine E X).power (-1 : ℤ))) :=
  D.exists_tangent_test_of_wedge_zero e hi i hz hm h

example (e : Basis (Fin 2) ℂ E) (hi : LinearIndependent ℂ D.forms)
    (i : J) (hz : ∀ j, holomorphicOneForms.wedge e (D.forms i) (D.forms j) = 0)
    (hm : IsMinimalSurface E X) (h : IsSurfaceOfGeneralType E X) (hJ : 2 ≤ Fintype.card J) :
    ∃ (ι : Type) (T : LineCocycle E X ι) (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y),
      (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ T.factor (T.indexAt x) (T.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      {x | V x = 0}.Finite ∧ 0 < T.intersectionNumber hm.dimension
        (T.homLine ((canonicalLine E X).power (-1 : ℤ))) := by
  obtain ⟨ι,T,V,hV,hf,ht⟩ := D.exists_tangent_test_of_wedge_zero e hi i hz hm h
  exact ⟨ι,T,V,hV,hf,by omega⟩

end

section
open Module TauCeti Function IsManifold

variable {B C : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]
  [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [T2Space C] [CompactSpace C] [ConnectedSpace C]
  {r : C → B} (hr : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ r) (hs : Surjective r) (hb : curveGenus B = 1)

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {q : X → C} (hq : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q) (hqs : Surjective q)

include hr hs hb hq hqs in
example :
    (∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (r ∘ q) x)) ↔
      curveGenus C = 1 ∧ ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) q x) :=
  surjective_mfderiv_comp_iff_genus_one hr hs hb hq hqs

end

section
open Module TauCeti Function IsManifold
open scoped ENat TauCeti.ComplexManifold

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p)
  [T2Space X] [CompactSpace B] [ConnectedSpace B]
  (hm : IsMinimalSurface E X) (h : IsSurfaceOfGeneralType E X)

include hp hs hm h in
example (hg : 0 < curveGenus B) :
    ∃ (ι : Type) (L : LineCocycle E X ι) (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y),
      (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      {x | V x = 0}.Finite ∧
      4 * (curveGenus B : ℤ) - 4 ≤ L.intersectionNumber hm.dimension (L.homLine ((canonicalLine E X).power (-1 : ℤ))) ∧
      ((L.intersectionNumber hm.dimension (L.homLine ((canonicalLine E X).power (-1 : ℤ))) = 0 ∧
        ∀ x, V x ≠ 0) ↔ curveGenus B = 1 ∧
        ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :=
  hm.exists_generalType_stein_test hp hs h hg

include hp hs h in
example : 2 ≤ bettiNumber X 2 :=
  h.two_le_secondBetti_of_surjective hp hs

include hm h in
example (hq : finrank ℂ (holomorphicCohomology E X 1) = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    3 ≤ eulerChar X :=
  hm.three_le_eulerChar_of_irregularity_zero h hq

include h in
example (hq : finrank ℂ (holomorphicCohomology E X 1) = 1)
    (hb : 2 ≤ firstBettiNumber X) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (p : X → C)
      (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p), Surjective p ∧ IsOpenMap p ∧
      (∀ c, IsConnected (p ⁻¹' {c})) ∧ curveGenus C = 1 ∧
      (∀ c, 2 ≤ LineCocycle.arithmeticGenus (fibreDivisorSection hp c)) ∧
      ∀ (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : C)
        (hr : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)),
        2 ≤ (regularFibreAtlas e hp c hr).genus :=
  h.exists_high_genus_fibration hq hb

include hm h in
example (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 1) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 ≤ eulerChar X :=
  hm.eulerChar_nonneg_of_small_irregularity h hq

include hm h in
example (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 1) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X ≤ 0 → eulerChar X = 0 ∧ firstBettiNumber X = 2 ∧ bettiNumber X 2 = 2 := by
  intro he
  rcases hm.small_irregularity_euler_alternative h hq with hx|⟨hx,_,ha,hb,_⟩
  · exact (he.not_gt hx).elim
  · exact ⟨hx,ha,hb⟩

end

section
open Module TauCeti Function TopologicalSpace
open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  {r : Y → X}
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : Y → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hc : ∀ b, IsPreconnected (p ⁻¹' {b})) (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hg : 0 < curveGenus B) (hr : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ r)
  (h : IsSurfaceOfGeneralType E X)

include h in
example (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 1) (M : MinimalModel E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (M.steps : ℤ) ≤ eulerChar X :=
  M.steps_le_eulerChar_of_generalType h hq

include h in
example (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 1) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X ≤ 0 → IsMinimalSurface E X := by
  intro he
  exact ((h.small_irregularity_euler_alternative hq).resolve_left he.not_gt).2.1

include h hr in
example : IsSurfaceOfGeneralType E Y :=
  h.of_surjective hr.contMDiff (surjective_of_compact_localDiffeomorph hr)

include hp hs hc in
example (s : integralFirstSections (⟨p,hp.continuous⟩ : C(Y,B)) ⊤) (hn : s ≠ 0) :
    curveGenus B < finrank ℂ (holomorphicCohomology E Y 1) :=
  curveGenus_lt_irregularity_of_integral_section hp hs hc s hn

include hp hs hc hd hg in
example (a : ↥(⊤ : Opens B))
    (α : RationalCohomology ↥(p ⁻¹' {a.val}) 1)
    (hf : α ∈ invariantFibreClasses (⟨p,hp.continuous⟩ : C(Y,B)) a 1) (hn : α ≠ 0) :
    2 ≤ finrank ℂ (holomorphicCohomology E Y 1) := by
  have := curveGenus_lt_irregularity_of_invariant hp hs hc hd a α hf hn
  omega

include hp hs hc hd hg hr h in
example (a : ↥(⊤ : Opens B))
    (α : RationalCohomology ↥(p ⁻¹' {a.val}) 1)
    (hf : α ∈ invariantFibreClasses (⟨p,hp.continuous⟩ : C(Y,B)) a 1) (hn : α ≠ 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X ≤ 0 → ∃ (M : MinimalModel E Y), IsSurfaceOfGeneralType E M.Space ∧
      2 ≤ finrank ℂ (holomorphicCohomology E M.Space 1) ∧
      (letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space; eulerChar M.Space ≤ 0) :=
  h.model_of_cover_invariant hp hs hc hd hg hr a α hf hn

end

section
open Module TauCeti
open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [ConnectedSpace Y] {p : Y → X}

example (h : IsSurfaceOfGeneralType E X) (hp : IsCoveringMap p) (hb : 2 < firstBettiNumber Y) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    letI := t2Space_of_coveringMap hp
    letI := liftAtlas E hp.isLocalHomeomorph
    letI := isManifold_liftAtlas (F := E) (𝕜 := ℂ) hp.isLocalHomeomorph
    eulerChar X ≤ 0 → ∃ (M : MinimalModel E Y), IsSurfaceOfGeneralType E M.Space ∧
      2 ≤ finrank ℂ (holomorphicCohomology E M.Space 1) ∧
      (letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space; eulerChar M.Space ≤ 0) :=
  h.model_of_cover_betti_ne_two hp hb.ne'

end

section

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X) {c : SurfaceClass}

-- The order is taken on the minimal model, even when the source has exceptional curves.
example (h : M.HasClass c) (hk : kodairaDimension E X = 0) :
    canonicalOrder E M.Space = firstPluricanonicalDegree E X := by
  rw [M.canonicalOrder_eq_of_hasClass h, if_pos hk]

example (h : M.HasClass c) (hk : kodairaDimension E X ≠ 0) :
    canonicalOrder E M.Space = 0 := by
  rw [M.canonicalOrder_eq_of_hasClass h, if_neg hk]

-- A multiple fibre is allowed. Both numbers refer to the original surface.
example (h : IsEllipticSurface E M.Space) (hχ : structureEulerChar E X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare X M.finrank = -(M.steps : ℤ) ∧ eulerChar X = (M.steps : ℤ) :=
  M.numbers_of_elliptic_model h hχ

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Function.Surjective p)
  (hm : IsMinimalSurface E X) (h : IsSurfaceOfGeneralType E X)

include hp hs hm h in
example (hb : 2 ≤ curveGenus B) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 < eulerChar X :=
  hm.eulerChar_pos_of_high_base_genus hp hs h hb

include hp hs hm h in
example (hb : 0 < curveGenus B) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 → curveGenus B = 1 :=
  fun hz ↦ ((hm.eulerChar_eq_zero_iff_positive_genus_map hp hs h hb).mp hz).1

end

section
open Filter CategoryTheory ComplexGeometry.Singular ANNS.AlgebraicTopology ANNS.Integral.SimplicialCochains
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Simplicial Topology ComplexConjugate

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]

example : curveGenus B = finrank ℂ (holomorphicCohomology ℂ B 1) :=
  curveGenus_eq_finrank_holomorphicCohomology B

example : realPeriodImage ℂ B 1 = ⊤ :=
  realPeriodImage_eq_top_curve B

example {g f : B → ℂ} (hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g)
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ f) (x : B)
    (hm : ∀ y, ‖g y‖ ^ 2 / 2 - (f y).im ≤ ‖g x‖ ^ 2 / 2 - (f x).im) :
    ∀ᶠ y in 𝓝 x, g y = g x ∧ f y = f x :=
  eventually_eq_of_square_im_max hg hf x hm

example (f : B → ℂ) (l : B → ℝ) (i j k : B) :
    (l i - l j - (f j * conj (f j - f i)).im) +
    (l j - l k - (f k * conj (f k - f j)).im) -
    (l i - l k - (f k * conj (f k - f i)).im) =
      ((f k - f j) * conj (f j - f i)).im :=
  Singular.area_difference_add f l i j k

example (a : SC (G := ℂ) (singularSet B) 1) (w : Cochain (singularSet B) ℝ 1)
    (hw : ∀ s, differential (singularSet B) ℝ 1 w s =
      (a.val ((singularSet B).δ 0 s) * conj (a.val ((singularSet B).δ 2 s))).im)
    (hh : singularToHolomorphic ℂ B (AddMonoidHom.id ℂ) 1
      (ordinaryClass (TopCat.of B) ℂ 1 a) = 0) :
    ordinaryClass (TopCat.of B) ℂ 1 a = 0 :=
  ordinaryClass_zero_of_area a w hw hh

end

section
open Singular RationalCohomology
open scoped ComplexConjugate

variable {I X Y : Type} [Fintype I] [TopologicalSpace X] [TopologicalSpace Y]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]

example (Q : I → I → ℚ) (z : I → ℂ) :
    periodArea Q (fun i ↦ conj (z i)) = -periodArea Q z :=
  periodArea_conj Q z

example (x y : I → ℚ) (z : I → ℂ) :
    periodArea (fun i j ↦ x i * y j) z =
      ((∑ j, (y j : ℂ) * z j) * conj (∑ i, (x i : ℂ) * z i)).im :=
  periodArea_product x y z

example (f : C(X,Y)) (x y : RationalCohomology Y 1) :
    periodCup X (pullback f 1 x) (pullback f 1 y) = pullback f 2 (periodCup Y x y) :=
  periodCup_pullback f x y

example (f : C(X,Y)) (n : ℕ) (x : RationalCohomology Y n) :
    rationalCochainCoordinates X n (pullback f n x) = pullback f n (rationalCochainCoordinates Y n x) :=
  rationalCochainCoordinates_pullback f x

example : finrank ℚ (RationalCohomology B 2) = 1 :=
  finrank_top_rationalCohomology_curve B

example (e : B ≃ₜ X) (Q : RationalCohomology X 2 ≃ₗ[ℚ] ℚ)
    {x : I → RationalCohomology X 1} (hx : LinearIndependent ℚ x)
    {z : I → ℂ} (hz : z ≠ 0)
    (h : ∑ i, z i • rationalToHolomorphic ℂ B 1 (pullback e.toContinuousMap 1 (x i)) = 0) :
    periodArea (fun i j ↦ Q (periodCup X (x i) (x j))) z ≠ 0 :=
  periodArea_ne_zero_of_homeomorph e Q hx hz h

end

section
open PeriodKernel RationalCohomology

variable {I J : Type} [Fintype I] [Fintype J] {Q : I → I → ℚ}

example (Q : I → I → ℚ) (r : ℝ) (v : I → ℂ) :
    periodArea Q ((r : ℂ) • v) = r ^ 2 * periodArea Q v :=
  periodArea_real_smul Q r v

example (A : (I → ℂ) →L[ℂ] (J → ℂ)) (v : I → ℂ) :
    conjugate A v = 0 ↔ A (fun i ↦ star (v i)) = 0 :=
  conjugate_kernel A v

example (P : (I → ℂ) →L[ℂ] (J → ℂ))
    (hp : ∀ v, P v = 0 → 0 ≤ periodArea Q v → v = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, 0 ≤ periodArea Q v → ‖v‖ ≤ c * ‖P v‖ :=
  exists_bound P hp

example {S : ℂ → Set (I → ℂ)} (hS : HasEquations S)
    (hn : ∀ t, ∀ v ∈ S t, v ≠ 0 → periodArea Q v ≠ 0) (t s : ℂ) : S t = S s :=
  hS.eq hn t s

variable {X : Type} [TopologicalSpace X]
  {Y : ℂ → Type} [∀ t, TopologicalSpace (Y t)] [∀ t, ChartedSpace ℂ (Y t)]
  [∀ t, IsManifold 𝓘(ℂ) ∞ (Y t)] [∀ t, T2Space (Y t)]
  [∀ t, CompactSpace (Y t)] [∀ t, ConnectedSpace (Y t)]

example
    {S : ℂ → Set (I → ℂ)} (hS : PeriodKernel.HasEquations S)
    (e : ∀ t : ℂ, Y t ≃ₜ X) {x : I → RationalCohomology X 1} (hx : LinearIndependent ℚ x)
    (h : ∀ t, ∀ z ∈ S t, ∑ i, z i • rationalToHolomorphic ℂ (Y t) 1
      (pullback (e t).toContinuousMap 1 (x i)) = 0) (t s : ℂ) : S t = S s :=
  hS.eq_of_marked_curves e hx h t s

end

section
open Function Filter TopologicalSpace RationalCohomology
open scoped Topology

section
variable {X B F Z : Type} [TopologicalSpace X] [TopologicalSpace B]
  [TopologicalSpace F] [TopologicalSpace Z] [LocallyPathConnectedSpace Z]
  {p : C(X,B)} {u : Z → B} (hu : Continuous u)
  (e : ∀ z, F ≃ₜ ↥(p ⁻¹' {u z})) (he : Continuous fun a : Z × F ↦ (e a.1 a.2).val)
  {U : Opens B} {t : Z} (ht : u t ∈ U)

include hu he ht in
example {Y : Type} [TopologicalSpace Y] [ContractibleSpace ↥U]
    (w : FibreProductChart p (U : Set B) Y) (x : RationalCohomology F 1) :
    ∃ α : RationalCohomology ↥(p ⁻¹' (U : Set B)) 1, ∀ᶠ s in 𝓝 t, ∀ hs : u s ∈ U,
      pullback (inclusionInTube p (U := U) ⟨u s,hs⟩) 1 α =
        pullback (e s).symm.toContinuousMap 1 x :=
  exists_marked_tube_class hu e he ht w x
end

example {I J B : Type} [Fintype I] [Fintype J] [TopologicalSpace B] [ChartedSpace ℂ B]
    {U : Opens B} {u : ℂ → B} {t : ℂ} (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ u) (ht : u t ∈ U)
    (f : I → J → HolomorphicFunction ℂ U) :
    ∃ A : ℂ → (I → ℂ) →L[ℂ] (J → ℂ), DifferentiableAt ℂ A t ∧
      ∀ s (hs : u s ∈ U) (v : I → ℂ), A s v = 0 ↔
        ∀ j, (∑ i, v i * f i j ⟨u s,hs⟩) = 0 :=
  exists_period_equation_matrix hu ht f

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [PreconnectedSpace X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p)
  (a : E ≃ₗ[ℂ] ℂ × ℂ)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : ∀ b, IsConnected (p ⁻¹' {b}))
  [SecondCountableTopology X] [SecondCountableTopology B] [Nontrivial B]
  {F I : Type} [TopologicalSpace F] [Fintype I]
  {u : ℂ → B} (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ u)
  (e : ∀ z, F ≃ₜ ↥(p ⁻¹' {u z}))
  (he : Continuous fun v : ℂ × F ↦ (e v.1 v.2).val)
  (x : Basis I ℚ (RationalCohomology F 1))

include hu he hc

example : PeriodKernel.HasEquations (fun t ↦ fibrePeriodRelations hp hpr a (u t) (fun y _ ↦ hd y) (e t) x) :=
  hasEquations_fibrePeriodRelations hp hpr a hd hc hu e he x

example (t s : ℂ) (v : I → ℂ) :
    v ∈ fibrePeriodRelations hp hpr a (u t) (fun y _ ↦ hd y) (e t) x ↔
    v ∈ fibrePeriodRelations hp hpr a (u s) (fun y _ ↦ hd y) (e s) x := by
  rw [fibrePeriodRelations_eq hp hpr a hd hc hu e he x t s]

example (w : ℂ) :
    fibrePeriodRelations hp hpr a (u w) (fun y _ ↦ hd y) (e w) x =
    fibrePeriodRelations hp hpr a (u 0) (fun y _ ↦ hd y) (e 0) x :=
  fibrePeriodRelations_eq hp hpr a hd hc hu e he x w 0
end

section
open PeriodKernel RationalCohomology

example (X : Type) [TopologicalSpace X] (n : ℕ)
    [Module.Finite ℤ (IntegralHomology X n)] :
    ∃ (I : Type) (_ : Fintype I) (b : Basis I ℚ (RationalCohomology X n)),
      ∀ f : C(X,X), ∀ i j, ∃ a : ℤ, b.repr (pullback f n (b j)) i = (a : ℚ) :=
  exists_basis_integral_pullback X n

example (X : Type) [TopologicalSpace X] (n : ℕ)
    [Module.Finite ℤ (IntegralHomology X n)] (q : RationalCohomology X n ≃ₗ[ℚ] ℚ)
    (e : X ≃ₜ X) :
    ∃ a : ℚ, (a = 1 ∨ a = -1) ∧ ∀ v, q (pullback e.toContinuousMap n v) = a * q v :=
  exists_sign_of_rank_one q e

example (c : ℝ) :
    {q : ℚ | (∃ a : ℤ, q = (a : ℚ)) ∧ ‖(q : ℂ)‖ ≤ c}.Finite :=
  finite_integral_entries c

section
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℚ V]
  (x : Basis I ℚ V)

example (f : V →ₗ[ℚ] V) {W : Type} [AddCommGroup W] [Module ℚ W] [Module ℂ W]
    (P : V →ₗ[ℚ] W) (z : I → ℂ) :
    (∑ i, transform (columns x f) z i • P (x i)) = ∑ i, z i • P (f (x i)) :=
  transform_relation x f P z
end

section
variable {I J : Type} [Fintype I] [Fintype J] {Q : I → I → ℚ}
  {A : (I → ℂ) →L[ℂ] (J → ℂ)}
  (hn : ∀ v, A v = 0 → v ≠ 0 → periodArea Q v ≠ 0)
  (hd : 2 * Fintype.card J ≤ Fintype.card I)

include hn hd

example (z : I → ℂ) : ∃ v w, A v = 0 ∧ A w = 0 ∧ z = v + (fun i ↦ star (w i)) :=
  exists_kernel_conjugate_sum hn hd z

example : {M : I → I → ℚ | (∀ i j, ∃ a : ℤ, M i j = (a : ℚ)) ∧
    (∀ z, A z = 0 → A (transform M z) = 0) ∧
    (∀ z, |periodArea Q (transform M z)| = |periodArea Q z|)}.Finite :=
  finite_integral_stabilizer hn hd
end

variable {X I : Type} [TopologicalSpace X] [Fintype I]
  [Module.Finite ℤ (IntegralHomology X 2)]
  (q : RationalCohomology X 2 ≃ₗ[ℚ] ℚ)
  (x : Basis I ℚ (RationalCohomology X 1))

example (e : X ≃ₜ X) (z : I → ℂ) :
    |periodArea (fun i j ↦ q (periodCup X (x i) (x j)))
      (transform (columns x (pullback e.toContinuousMap 1)) z)| =
    |periodArea (fun i j ↦ q (periodCup X (x i) (x j))) z| :=
  abs_periodArea_pullback q x e z

example {S : ℂ → Set (I → ℂ)} (hS : HasEquations S)
    (hn : ∀ v ∈ S 0, v ≠ 0 → periodArea (fun i j ↦ q (periodCup X (x i) (x j))) v ≠ 0)
    {W : Type} (e : W → (X ≃ₜ X))
    (hint : ∀ w i j, ∃ a : ℤ, x.repr (pullback (e w).toContinuousMap 1 (x j)) i = (a : ℚ))
    (hp : ∀ w z, z ∈ S 0 → transform (columns x (pullback (e w).toContinuousMap 1)) z ∈ S 0) :
    (Set.range fun w ↦ pullback (e w).toContinuousMap 1).Finite :=
  finite_period_pullbacks q x hS 0 hn e hint hp
end

section
open Function RationalCohomology

section
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace F]
  {p : X → B} {a b c : B}
  (e : F ≃ₜ ↥(p ⁻¹' {a})) (d : F ≃ₜ ↥(p ⁻¹' {b})) (h : a = b)

example (x : F) : (d (changeMarking e d h x)).val = (e x).val :=
  changeMarking_apply e d h x

example (g : F ≃ₜ ↥(p ⁻¹' {c})) (h' : b = c) :
    (changeMarking e d h).trans (changeMarking d g h') =
      changeMarking e g (h.trans h') :=
  changeMarking_trans e d h g h'
end

section
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace F]
  {p : X → B} {u : ℂ → B} (e : ∀ z, F ≃ₜ ↥(p ⁻¹' {u z}))
  [T2Space X] [CompactSpace F]
  (he : Continuous fun z : ℂ × F ↦ (e z.1 z.2).val)

include he

example (n : ℕ) (v w : translationPeriods u) :
    homeomorphPullback (markingReturn e (v+w)) n =
      homeomorphPullback (markingReturn e v) n * homeomorphPullback (markingReturn e w) n :=
  homeomorphPullback_markingReturn_add e he n v w

example (n : ℕ)
    (hf : (Set.range fun w ↦ pullback (markingReturn e w).toContinuousMap n).Finite) :
    ∃ m : ℕ, 0 < m ∧ ∀ w : translationPeriods u,
      pullback (markingReturn e (m • w)).toContinuousMap n = LinearMap.id :=
  exists_nsmul_markingReturn e he n hf

example (hf : (Set.range fun w ↦ pullback (markingReturn e w).toContinuousMap 1).Finite) :
    ∃ m : ℕ, 0 < m ∧ ∀ w : ℂ, Periodic u w →
      ∀ g : C(F, ↥(p ⁻¹' {u 0})), (∀ x, (g x).val = (e (m * w) x).val) →
        pullback g 1 = pullback (e 0).toContinuousMap 1 :=
  exists_multiple_pullback_return e he 1 hf
end

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [PreconnectedSpace X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p)
  (d : finrank ℂ E = 2)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : ∀ b, IsConnected (p ⁻¹' {b}))
  [SecondCountableTopology X] [SecondCountableTopology B] [Nontrivial B]
  {F : Type} [TopologicalSpace F]
  {u : ℂ → B} (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ u)
  (e : ∀ z, F ≃ₜ ↥(p ⁻¹' {u z}))
  (he : Continuous fun v : ℂ × F ↦ (e v.1 v.2).val)

include hp hpr hd hc hu he

example (a : E ≃ₗ[ℂ] ℂ × ℂ) :
    (Set.range fun w ↦ pullback (markingReturn e w).toContinuousMap 1).Finite :=
  finite_range_markingReturn hp hpr a hd hc hu e he

include d in
example : ∃ m : ℕ, 0 < m ∧ ∀ w : ℂ, Periodic u w →
      ∀ g : C(F, ↥(p ⁻¹' {u 0})), (∀ x, (g x).val = (e (m * w) x).val) →
        pullback g 1 = pullback (e 0).toContinuousMap 1 :=
  exists_multiple_regular_fibre_returns hp hpr d hd hc hu e he

include d in
example (w : ℂ) (hw : Periodic u w) :
    ∃ m : ℕ, 0 < m ∧ ∀ g : C(F, ↥(p ⁻¹' {u 0})),
      (∀ x, (g x).val = (e (m * w) x).val) →
      pullback g 1 = pullback (e 0).toContinuousMap 1 := by
  obtain ⟨m,hm,h⟩ := exists_multiple_regular_fibre_returns hp hpr d hd hc hu e he
  exact ⟨m,hm,h w hw⟩
end


section
open SurfaceIndex LineCocycle
open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]

example {ι : Type} (d : finrank ℂ E = 2) {K : LineCocycle E X ι}
    (ha : algebraicDimension E X = 2) (h : K.IsNefOnCurves d)
    (hp : 0 < K.intersectionNumber d K)
    {s : K.sections} (D : IsCompactDivisor s) (hz : ∃ x, s.val x = 0) :
    (D.powSection 2).IsNumericallyConnected d :=
  connected_power_of_positive ha h hp D hz (by decide)

example {α β : holomorphicOneForms E X} (h : HasLocalPrimitives α)
    (k : HasLocalPrimitives β) (c : ℂ) : HasLocalPrimitives (α + c • β) :=
  h.add (k.smul c)

example {Z : Set X} (a : EmbeddedAtlas ℂ E Z)
    (hk : IsCompact Z) (hc : IsConnected Z) (hg : a.genus = 1) :
    Nontrivial (RationalCohomology Z 1) :=
  a.nontrivial_rationalCohomology_of_genus_pos hk hc (by omega)

example (h : IsSurfaceOfGeneralType E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 < eulerChar X :=
  h.eulerChar_pos

example (M : MinimalModel E X) (h : IsSurfaceOfGeneralType E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (M.steps : ℤ) < eulerChar X :=
  M.steps_lt_eulerChar_of_generalType h

example (h : IsSurfaceOfGeneralType E X) (hm : IsMinimalSurface E X)
    (hq : 2 ≤ finrank ℂ (holomorphicCohomology E X 1)) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 < eulerChar X :=
  positive_of_irregularity hm h hq

variable {B F : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] [Nontrivial B] [TopologicalSpace F]
  {p : X → B} {u : ℂ → B}

example (T : FibreMotion p u F) (w : ℂ) (hw : u w = u 0) :
    RationalCohomology ↥(p ⁻¹' {u 0}) 1 →ₗ[ℚ] RationalCohomology F 1 :=
  RationalCohomology.pullback (T.atReturn w hw) 1

example (T : FibreMotion p u F) (d : finrank ℂ E = 2)
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
    (hd : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : ∀ b, IsConnected (p ⁻¹' {b})) (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ u)
    (hret : ∀ w : ℂ, u w = u 0 → ∀ z, u (z + w) = u z) :
    T.HasFinitePeriods :=
  T.hasFinitePeriods_of_submersion d hp hd hc hu hret

end

section
open TopologicalSpace

example {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
    [T2Space X] {p : C(X,B)} {u : ℂ → B} (T : FibreMotion p u F)
    (hu : IsCoveringMap u) [CompactSpace ↥(p ⁻¹' {u 0})]
    (hr : ∀ z (h : u z = u 0), RationalCohomology.pullback (T.atReturn z h) 1 =
      RationalCohomology.pullback (T.atReturn 0 rfl) 1)
    (α : RationalCohomology ↥(p ⁻¹' {u 0}) 1) :
    α ∈ invariantFibreClasses p (⟨u 0,trivial⟩ : ↥(⊤ : Opens B)) 1 :=
  T.mem_invariant_of_returns hu hr α

end

section
open PointBlowup
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X]
  {ι κ : Type*} (L : LineCocycle E X ι) (P : LineCocycle E X κ)

example :
    (signedTransform e a L (-1)).intersectionNumber (finrank_eq_two e)
      (transformLine e a P 1) = L.intersectionNumber (finrank_eq_two e) P + 1 := by
  rw [← signedTransform_natCast, intersectionNumber_signedTransform]
  simp

example :
    (signedTransform e a L (-1)).holomorphicEulerChar = L.holomorphicEulerChar := by
  have h := holomorphicEulerChar_signedTransform e a L (-1)
  norm_num at h
  omega

example :
    (transformLine e a L 1).holomorphicEulerChar = L.holomorphicEulerChar - 1 := by
  have h := holomorphicEulerChar_signedTransform e a L ((1 : ℕ) : ℤ)
  rw [signedTransform_natCast] at h
  norm_num at h
  omega

example :
    ∃ A B : LineCocycle E (PointBlowup e a) (PointBlowup e a),
      A.intersectionNumber (finrank_eq_two e) B = 0 ∧
      ((A.tensor B).holomorphicEulerChar + structureEulerChar E (PointBlowup e a) =
          A.holomorphicEulerChar + B.holomorphicEulerChar ↔
        (L.tensor P).holomorphicEulerChar - L.holomorphicEulerChar - P.holomorphicEulerChar +
          structureEulerChar E X = L.intersectionNumber (finrank_eq_two e) P) := by
  obtain ⟨A,B,hAB,h⟩ := exists_orthogonal_euler_pair e a L P
  exact ⟨A,B,hAB,by omega⟩

example (hk : (canonicalLine E X).holomorphicEulerChar = structureEulerChar E X)
    (hl : (L.homLine (canonicalLine E X)).holomorphicEulerChar = L.holomorphicEulerChar)
    (h : ∀ A B : LineCocycle E (PointBlowup e a) (PointBlowup e a),
      A.intersectionNumber (finrank_eq_two e) B = 0 →
      (A.tensor B).holomorphicEulerChar + structureEulerChar E (PointBlowup e a) =
        A.holomorphicEulerChar + B.holomorphicEulerChar) :
    L.riemannRochDifference (finrank_eq_two e) = 0 :=
  sub_eq_zero.mpr (surfaceRiemannRoch_of_orthogonal_pairs e a L hk hl h)

example (hk : (canonicalLine E X).holomorphicEulerChar = structureEulerChar E X)
    (h : ∀ A B : LineCocycle E (PointBlowup e a) (PointBlowup e a),
      A.intersectionNumber (finrank_eq_two e) B = 0 →
      (A.tensor B).holomorphicEulerChar + structureEulerChar E (PointBlowup e a) =
        A.holomorphicEulerChar + B.holomorphicEulerChar) :
    ((canonicalLine E X).power (-1 : ℤ)).holomorphicEulerChar =
      structureEulerChar E X + canonicalSquare X (finrank_eq_two e) := by
  obtain ⟨A,B,hAB,he⟩ := exists_orthogonal_anticanonical_pair e a hk
  have := h A B hAB
  omega

end

section
open CategoryTheory SheafScalars

variable {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  (h : LocallyContractibleSpace X) [FiniteCWType X]

include h

example (q : ℕ) : finrank ℂ ((SheafScalars.constant X).H q) = (bettiNumber X q).toNat :=
  finrank_constant h q

example : (SheafScalars.constant X).FiniteCohomology := finiteCohomology_constant h

example : (SheafScalars.constant X).eulerChar = TauCeti.eulerChar X := eulerChar_constant h

end

section
open CategoryTheory SheafScalars
variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  (A : SheafOfModules.{0} (holomorphicStructureSheaf E X))

example (q : ℕ) :
    (ofModule A).H q ≃ₗ[ℂ] moduleCohomology A q := moduleEquiv A q

example : (ofModule A).eulerChar = moduleEulerChar A := eulerChar_ofModule A

end

section
open CategoryTheory SheafScalars
variable {I : Type} [Category.{0} I] {J : GrothendieckTopology I}
  [HasSheafify J AddCommGrpCat.{0}]
  [CategoryTheory.HasExt.{0} (Sheaf J AddCommGrpCat.{0})]
  {S : ShortComplex (Sheaf J AddCommGrpCat.{0})}
  {a : SheafScalars S.X₁} {b : SheafScalars S.X₂} {c : SheafScalars S.X₃}
  (h : S.ShortExact) (hf : Compatible a b S.f) (hg : Compatible b c S.g)

include h hf hg

example (q : ℕ) : Function.Exact (hg.map q) (connecting h hf hg q) :=
  exact_connecting h hf hg q

example (ha : a.FiniteCohomology) (hb : b.FiniteCohomology) : c.FiniteCohomology :=
  finiteCohomology_quotient h hf hg ha hb

example (ha : a.FiniteCohomology) (hc : c.FiniteCohomology) :
    b.eulerChar = a.eulerChar + c.eulerChar :=
  eulerChar_add h hf hg ha (finiteCohomology_extension h hf hg ha hc) hc

end

section
open HolomorphicDeRham Filter
open scoped Topology
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {x a : X} {α β : X → E →L[ℂ] ℂ} (e : Basis (Fin 2) ℂ E)

example {g : E → ℂ} {z : E} (h : ContDiffAt ℂ ∞ g z) :
    exterior e (fderiv ℂ g) z = 0 := exterior_fderiv e h

example (h : RegularAt α x) (ha : x ∈ (chartAt E a).source) :
    exterior e (inChart α a) (chartAt E a x) = transition E x a x * differential e α x :=
  exterior_inChart e h ha

example (h : RegularAt α x) (z : ℂ) :
    differential e (z • α) x = z • differential e α x := differential_smul e z h

example (h : ∀ᶠ y in 𝓝 x, RegularAt α y) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ transition E y x y * differential e α y) x :=
  differential_regular e h (mem_chart_source E x)

example (f : X → ℂ) (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f y) :
    differential e (mvfderiv 𝓘(ℂ,E) f) x = 0 := differential_gradient e hf

example (h : ∀ᶠ y in 𝓝 x, RegularAt α y ∧ differential e α y = 0) :
    ∃ f : X → ℂ, ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f y ∧
      mvfderiv 𝓘(ℂ,E) f y = α y := exists_local_primitive e h

example [FiniteDimensional ℂ E] (s : X → ℂ)
    (h : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun z ↦ transition E z x z * s z) y) :
    ∃ α : X → E →L[ℂ] ℂ, ∀ᶠ y in 𝓝 x, RegularAt α y ∧ differential e α y = s y :=
  exists_local_top_primitive e h

end

section
open CategoryTheory HolomorphicDeRham Filter TopologicalSpace
open scoped Topology TauCeti.ComplexManifold
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U : Opens X} {x : X}

example (f : HolomorphicFunction E U) : gradient f = 0 ↔ IsLocallyConstant f :=
  gradient_eq_zero_iff f

example : (firstComplex E X).Exact ∧ Mono (inclusion E X) := first_exact E X

variable [FiniteDimensional ℂ E] (e : Basis (Fin 2) ℂ E)

example (s : sections E U) (hs : exteriorSection e s = 0) (hx : x ∈ U) :
    ∃ (V : Opens X) (i : V ≤ U), x ∈ V ∧
      ∃ f : HolomorphicFunction E V, gradient f = HolomorphicDeRham.restrict i s :=
  exists_gradient e s hs hx

example (s : (canonicalLine E X).sectionsOn U) (hx : x ∈ U) :
    ∃ (V : Opens X) (i : V ≤ U), x ∈ V ∧
      ∃ r : sections E V, exteriorSection e r = (canonicalLine E X).restrictSections i s :=
  exists_exteriorSection e s hx

example : (middleComplex X e).Exact := middle_exact X e

example : Epi (d₁ X e) := epi_d₁ X e

example : SheafScalars.Compatible (SheafScalars.ofModule (cotangent E X))
    (SheafScalars.ofModule (canonicalLine E X).moduleSheaf) (d₁ X e) :=
  compatible_d₁ X e

variable [T2Space X] [CompactSpace X]

example (d : finrank ℂ E = 2) (q : ℕ) :
    FiniteDimensional ℂ (moduleCohomology (cotangent E X) q) :=
  finite_cotangent X d q

example (d : finrank ℂ E = 2) :
    ∀ᶠ q in atTop, Subsingleton (moduleCohomology (cotangent E X) q) :=
  eventually_subsingleton_cotangent X d

example (d : finrank ℂ E = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    TauCeti.eulerChar X = structureEulerChar E X - moduleEulerChar (cotangent E X) +
      (canonicalLine E X).holomorphicEulerChar :=
  HolomorphicDeRham.eulerChar_eq X d

end

section
open CategoryTheory HolomorphicDeRham TopologicalSpace
open scoped TauCeti.ComplexManifold
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

example : moduleCohomology (cotangent E X) 0 ≃ₗ[ℂ] holomorphicOneForms E X :=
  HolomorphicDeRham.cohomologyZero E X

variable [FiniteDimensional ℂ E] {I : Type} [Fintype I] (e : Basis I ℂ E)
  {a : X} {U : Opens X}

example (h : U ≤ chartOpen E a) :
    (I → HolomorphicFunction E U) ≃ₗ[HolomorphicFunction E U] sections E U :=
  expansionEquiv e h

example [DecidableEq I] (h : U ≤ chartOpen E a) (i j : I) :
    coefficient e h i (HolomorphicDeRham.restrict h (HolomorphicDeRham.frame e a j)) =
      if j = i then 1 else 0 :=
  coefficient_frame e h i j

example : (cotangent E X).IsLocallyFree := HolomorphicDeRham.isLocallyFree E X

example (x : X) : finrank ℂ (moduleFibre (cotangent E X) x) = finrank ℂ E :=
  HolomorphicDeRham.finrank_moduleFibre E x

example (b : Basis (Fin 2) ℂ E) (x : E) :
    exterior b (fun z ↦ b.coord 0 z • (b.coord 1).toContinuousLinearMap) x = 1 := by
  let A := (b.coord 0).toContinuousLinearMap.smulRight (b.coord 1).toContinuousLinearMap
  change exterior b A x = 1
  rw [exterior, A.hasFDerivAt.fderiv]
  simp [A,Basis.coord_apply]

variable [T2Space X]

example : IsCoherent (cotangent E X) := HolomorphicDeRham.isCoherent E X

variable [CompactSpace X]

example : FiniteDimensional ℂ (holomorphicOneForms E X) :=
  finiteDimensional_holomorphicOneForms E X

example (d : finrank ℂ E = 2) (h : (canonicalLine E X).IsTrivial) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    TauCeti.eulerChar X = 2 * structureEulerChar E X - moduleEulerChar (cotangent E X) :=
  HolomorphicDeRham.eulerChar_eq_of_isTrivial d h

end

end ComplexGeometry.Tests
