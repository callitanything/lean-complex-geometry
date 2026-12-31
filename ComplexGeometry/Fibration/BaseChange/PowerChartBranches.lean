module
public import ComplexGeometry.Manifold.Covering.Lift.HolomorphicLiftGerms
public import ComplexGeometry.Curve.Map.FibreRootCover
public import ComplexGeometry.Manifold.Germ.PowerBranches
public import ComplexGeometry.Topology.Covering.SheafBranches
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import ComplexGeometry.Manifold.Open.OpenExtension

/-! # Holomorphic lift branches in power charts -/

public noncomputable section
open CategoryTheory Opposite TopologicalSpace Function Set Filter IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open TauCeti.RiemannSurface

variable {E X D B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} {q : D → B} {b : B} (A : FibrePowerCharts q b) (U : Opens X) (m : ℕ)

variable (E p) in
/-- A local power equation compatible with all the power charts over a base value. -/
structure FibreLiftPowerData where
  coordinate : U → ℂ
  regular : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ coordinate
  power : ∀ x : U, coordinate x ^ m = curveParameter b (p x.val)
  charts_cover : ∀ x : U, A.Covers (p x.val)
  order : ∀ i : ↥(q ⁻¹' {b}), localMultiplicity q i.val = m
  nonzero_germ : ∀ x : U, ¬ ∀ᶠ y in 𝓝 x, coordinate y = 0

variable {A U m} (H : FibreLiftPowerData E p A U m)

/-- A root of unity and a chart over the base value determine a local lift. -/
def FibreLiftPowerData.branch (i : ↥(q ⁻¹' {b})) (ζ : {z : ℂ // z ^ m = 1}) : U → D :=
  fun x ↦ (A.chart i).symm (ζ.val * H.coordinate x)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ) ∞ D] [IsManifold 𝓘(ℂ) ∞ B] in
/-- The value of a local branch in its power chart. -/
theorem FibreLiftPowerData.branch_apply (i : ↥(q ⁻¹' {b}))
    (ζ : {z : ℂ // z ^ m = 1}) (x : U) :
    H.branch i ζ x = (A.chart i).symm (ζ.val * H.coordinate x) := by
  unfold FibreLiftPowerData.branch
  rfl

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ) ∞ D] [IsManifold 𝓘(ℂ) ∞ B] in
theorem FibreLiftPowerData.branch_target (i : ↥(q ⁻¹' {b}))
    (ζ : {z : ℂ // z ^ m = 1}) (x : U) :
    ζ.val * H.coordinate x ∈ (A.chart i).target := by
  apply (H.charts_cover x).roots i
  rw [H.order i, mul_pow, ζ.property, one_mul, H.power]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ) ∞ D] [IsManifold 𝓘(ℂ) ∞ B] in
theorem FibreLiftPowerData.branch_smooth (i : ↥(q ⁻¹' {b}))
    (ζ : {z : ℂ // z ^ m = 1}) : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (H.branch i ζ) := by
  intro x
  have he : A.chart i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ∞ D := by
    rw [← IsManifold.maximalAtlas_eq_of_ne_zero (m := 1) (n := ∞) (by simp) (by simp)]
    exact A.compatible i
  exact (contMDiffAt_symm_of_mem_maximalAtlas he (H.branch_target i ζ x)).comp x
    (contMDiffAt_const.mul (H.regular x))

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ) ∞ D] [IsManifold 𝓘(ℂ) ∞ B] in
theorem FibreLiftPowerData.branch_lifts (i : ↥(q ⁻¹' {b}))
    (ζ : {z : ℂ // z ^ m = 1}) (x : U) : q (H.branch i ζ x) = p x.val := by
  apply (H.charts_cover x).map_root i
  rw [H.order i, mul_pow, ζ.property, one_mul, H.power]

/-- The local branch as a section of the sheaf of holomorphic lifts. -/
def FibreLiftPowerData.branchSection (i : ↥(q ⁻¹' {b})) (ζ : {z : ℂ // z ^ m = 1}) :
    (holomorphicLiftSheaf E p q).presheaf.obj (op U) :=
  holomorphicLiftSection E p q U (H.branch i ζ) (H.branch_smooth i ζ) (H.branch_lifts i ζ)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ) ∞ D] [IsManifold 𝓘(ℂ) ∞ B] in
/-- The section associated with a branch has the branch as its underlying map. -/
theorem FibreLiftPowerData.branchSection_val (i : ↥(q ⁻¹' {b}))
    (ζ : {z : ℂ // z ^ m = 1}) : (H.branchSection i ζ).val = H.branch i ζ := by
  unfold FibreLiftPowerData.branchSection
  exact holomorphicLiftSection_val E p q U _ _ _

/-- The germ represented by a power-chart branch. -/
def FibreLiftPowerData.branchGerm (x : U)
    (v : ↥(q ⁻¹' {b}) × {z : ℂ // z ^ m = 1}) :
    (holomorphicLiftSheaf E p q).presheaf.stalk x.val :=
  (holomorphicLiftSheaf E p q).presheaf.germ U x.val x.property (H.branchSection v.1 v.2)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ) ∞ D] [IsManifold 𝓘(ℂ) ∞ B] in
/-- The branch germ is represented by its branch section. -/
theorem FibreLiftPowerData.branchGerm_apply (x : U)
    (v : ↥(q ⁻¹' {b}) × {z : ℂ // z ^ m = 1}) :
    H.branchGerm x v = (holomorphicLiftSheaf E p q).presheaf.germ U x.val x.property
      (H.branchSection v.1 v.2) := by
  unfold FibreLiftPowerData.branchGerm
  rfl

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ) ∞ D] [IsManifold 𝓘(ℂ) ∞ B] in
theorem FibreLiftPowerData.branchGerm_injective (x : U) : Function.Injective (H.branchGerm x) := by
  intro ⟨i,ζ⟩ ⟨j,η⟩ h
  have heval : H.branch i ζ x = H.branch j η x := by
    have hv := congrArg (TopCat.stalkToFiber (holomorphicLiftPredicate E p q) x.val) h
    change TopCat.stalkToFiber (holomorphicLiftPredicate E p q) x.val
      ((holomorphicLiftSheaf E p q).presheaf.germ U x.val x.property (H.branchSection i ζ)) =
      TopCat.stalkToFiber (holomorphicLiftPredicate E p q) x.val
      ((holomorphicLiftSheaf E p q).presheaf.germ U x.val x.property (H.branchSection j η)) at hv
    rw [TopCat.stalkToFiber_germ, TopCat.stalkToFiber_germ] at hv
    exact hv
  have hi : H.branch i ζ x ∈ (A.chart i).source :=
    (A.chart i).map_target (H.branch_target i ζ x)
  have hj : H.branch i ζ x ∈ (A.chart j).source := heval.symm ▸
    (A.chart j).map_target (H.branch_target j η x)
  have hij : i = j := A.unique_index i j hi hj
  subst j
  congr 1
  apply Subtype.ext
  apply (root_multiples_eventuallyEq_iff ζ.val η.val (H.nonzero_germ x)).mp
  obtain ⟨W,hW,i₁,i₂,he⟩ := (holomorphicLiftSheaf E p q).presheaf.germ_eq
    x.val x.property x.property (H.branchSection i ζ) (H.branchSection i η) h
  have hn : ∀ᶠ y : U in 𝓝 x, y.val ∈ W :=
    (W.isOpen.preimage continuous_subtypeVal).mem_nhds hW
  filter_upwards [hn] with y hy
  have hh := congrFun (congrArg Subtype.val he) ⟨y.val,hy⟩
  change H.branch i ζ y = H.branch i η y at hh
  have hc := congrArg (A.chart i) hh
  change (A.chart i) ((A.chart i).symm (ζ.val * H.coordinate y)) =
    (A.chart i) ((A.chart i).symm (η.val * H.coordinate y)) at hc
  rw [(A.chart i).right_inv (H.branch_target i ζ y),
    (A.chart i).right_inv (H.branch_target i η y)] at hc
  exact hc


omit [IsManifold 𝓘(ℂ) ∞ D] [IsManifold 𝓘(ℂ) ∞ B] in
/-- Every germ of a lift is represented by one of the power-chart branches. -/
theorem FibreLiftPowerData.branchGerm_surjective (x : U) : Function.Surjective (H.branchGerm x) := by
  intro t
  let F := (holomorphicLiftSheaf E p q).presheaf
  obtain ⟨W,hxW,s,hs⟩ := F.exists_germ_eq t
  have hsmooth : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ s.val := s.property.1
  obtain ⟨f,hf,hfx⟩ := exists_contMDiffAt_open_extension W s.val hsmooth x.val hxW
  obtain ⟨g,hg,hgx⟩ := exists_contMDiffAt_open_extension U H.coordinate H.regular x.val x.property
  have hq : q (f x.val) = p x.val := by
    rw [hf ⟨x.val,hxW⟩]
    exact s.property.2 ⟨x.val,hxW⟩
  obtain ⟨i,hi⟩ := (H.charts_cover x).cover (f x.val) hq
  have hm : 0 < m := by simpa [H.order i] using A.pos i
  have he : A.chart i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ∞ D := by
    rw [← IsManifold.maximalAtlas_eq_of_ne_zero (m := 1) (n := ∞) (by simp) (by simp)]
    exact A.compatible i
  have hcoord : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ A.chart i (f y)) x.val :=
    (contMDiffAt_of_mem_maximalAtlas he hi).comp x.val hfx
  have hW : ∀ᶠ y in 𝓝 x.val, y ∈ W := W.isOpen.mem_nhds hxW
  have hU : ∀ᶠ y in 𝓝 x.val, y ∈ U := U.isOpen.mem_nhds x.property
  have hchart : ∀ᶠ y in 𝓝 x.val, f y ∈ (A.chart i).source :=
    hfx.continuousAt.eventually ((A.chart i).open_source.mem_nhds hi)
  have hpow : ∀ᶠ y in 𝓝 x.val, (A.chart i (f y)) ^ m = g y ^ m := by
    filter_upwards [hW,hU,hchart] with y hyW hyU hyC
    have hqy : q (f y) = p y := by
      rw [hf ⟨y,hyW⟩]
      exact s.property.2 ⟨y,hyW⟩
    have hh := A.power i (f y) hyC
    rw [H.order i, hqy] at hh
    rw [hg ⟨y,hyU⟩, H.power ⟨y,hyU⟩]
    exact hh.symm
  obtain ⟨ζ,hζ,hroot⟩ := eventuallyEq_root_mul_of_pow_eq hm hcoord hgx hpow
  let z : {z : ℂ // z ^ m = 1} := ⟨ζ,hζ⟩
  have hlocal : ∀ᶠ y in 𝓝 x.val, ∃ (hyU : y ∈ U) (hyW : y ∈ W),
      H.branch i z ⟨y,hyU⟩ = s.val ⟨y,hyW⟩ := by
    filter_upwards [hW,hU,hchart,hroot] with y hyW hyU hyC hyR
    refine ⟨hyU,hyW,?_⟩
    rw [← hf ⟨y,hyW⟩]
    apply (A.chart i).injOn
      ((A.chart i).map_target (H.branch_target i z ⟨y,hyU⟩)) hyC
    change (A.chart i) ((A.chart i).symm (ζ * H.coordinate ⟨y,hyU⟩)) = A.chart i (f y)
    rw [(A.chart i).right_inv (H.branch_target i z ⟨y,hyU⟩), ← hg ⟨y,hyU⟩]
    exact hyR.symm
  obtain ⟨V,hV,hVo,hxV⟩ := mem_nhds_iff.mp hlocal
  let V' : Opens X := ⟨V,hVo⟩
  have hVU : V' ≤ U := fun y hy ↦ (hV hy).choose
  have hVW : V' ≤ W := fun y hy ↦ (hV hy).choose_spec.choose
  let iU : V' ⟶ U := homOfLE hVU
  let iW : V' ⟶ W := homOfLE hVW
  refine ⟨(i,z),?_⟩
  rw [← hs]
  apply F.germ_ext V' hxV iU iW
  apply Subtype.ext
  funext y
  exact (hV y.property).choose_spec.choose_spec


omit [IsManifold 𝓘(ℂ) ∞ D] [IsManifold 𝓘(ℂ) ∞ B] in
/-- The power-chart branches enumerate the germs of local lifts. -/
theorem FibreLiftPowerData.branchGerm_bijective (x : U) : Bijective (H.branchGerm x) :=
  ⟨H.branchGerm_injective x, H.branchGerm_surjective x⟩

omit [IsManifold 𝓘(ℂ) ∞ D] [IsManifold 𝓘(ℂ) ∞ B] in
/-- Local power data on connected neighbourhoods make the germ projection a covering. -/
theorem holomorphicLiftBase_isCovering_of_powerData
    (h : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ IsPreconnected (U : Set X) ∧
      ∃ (b : B) (m : ℕ) (A : FibrePowerCharts q b), Nonempty (FibreLiftPowerData E p A U m)) :
    IsCoveringMap (holomorphicLiftBase E p q) := by
  apply etale_covering_of_local_branches (holomorphicLiftSheaf E p q)
  intro x
  obtain ⟨U,hx,hU,b,m,A,⟨H⟩⟩ := h x
  refine ⟨U,hx,hU,↥(q ⁻¹' {b}) × {z : ℂ // z ^ m = 1},
    (fun v ↦ H.branchSection v.1 v.2),?_⟩
  intro y hy
  exact H.branchGerm_bijective ⟨y,hy⟩

end ComplexGeometry
