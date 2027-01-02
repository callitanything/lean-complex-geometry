module
public import ComplexGeometry.Fibration.BaseChange.PowerChartBranches
import ComplexGeometry.Surface.Elliptic.Period.LocalFiberPower
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
import ComplexGeometry.Manifold.Germ.AnalyticChart

/-! # A covering from matching fiber multiplicities -/

public noncomputable section
open CategoryTheory Opposite TopologicalSpace Function Set Filter IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open TauCeti.RiemannSurface

variable {E X D B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [PreconnectedSpace X]
  [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [Nontrivial B]
  {p : X → B} {q : D → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hqclosed : IsClosedMap q) (hqsurj : Surjective q)
  (hf : ∀ b : B, (q ⁻¹' {b}).Finite)
  (hmatch : ∀ (b : B) (i : ↥(q ⁻¹' {b})),
    localMultiplicity q i.val = fiberMultiplicity hp hs b)

include hp hs hq hqclosed hf hmatch in
/-- Construct the lift branches using a prescribed local power coordinate. -/
theorem exists_powerData_of_local_power_at (x : X) (g : X → ℂ)
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x)
    (hpow : ∀ᶠ y in 𝓝 x, curveParameter (p x) (p y) = g y ^ fiberMultiplicity hp hs (p x)) :
    ∃ (U : Opens X), x ∈ U ∧ IsPreconnected (U : Set X) ∧
      ∃ (A : FiberPowerCharts q (p x))
        (H : FiberLiftPowerData E p A U (fiberMultiplicity hp hs (p x))),
        ∀ y : U, H.coordinate y = g y.val := by
  let : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace E X
  let b := p x
  let n := fiberMultiplicity hp hs b
  let hfinite := hf b
  let : Finite ↥(q ⁻¹' {b}) := hfinite.to_subtype
  let A := fiberPowerCharts hq hfinite
  have hcov : ∀ᶠ y in 𝓝 x, A.Covers (p y) :=
    (hp x).continuousAt.tendsto.eventually (A.eventually_covers hqclosed)
  have hreg := eventually_contMDiffAt_scalar hg
  have hsrc : ∀ᶠ y in 𝓝 x, p y ∈ (chartAt ℂ b).source := by
    apply (hp x).continuousAt.eventually
    exact (chartAt ℂ b).open_source.mem_nhds (mem_chart_source ℂ b)
  obtain ⟨V,hV,hVo,hxV⟩ := mem_nhds_iff.mp (((hpow.and hreg).and hsrc).and hcov)
  let C := connectedComponentIn V x
  let U : Opens X := ⟨C,hVo.connectedComponentIn⟩
  have hxU : x ∈ U := mem_connectedComponentIn hxV
  have hsub : (U : Set X) ⊆ V := connectedComponentIn_subset V x
  obtain ⟨c,hc⟩ := exists_ne b
  obtain ⟨w,hw⟩ := hs c
  have hd := dense_fiberDivisorSection hp b ⟨w, by rw [hw]; exact hc⟩
  let H : FiberLiftPowerData E p A U n :=
    { coordinate := fun y ↦ g y.val
      regular := by
        intro y
        exact (contMDiffAt_subtype_iff (f := g) (x := y)).mpr ((hV (hsub y.property)).1.1.2)
      power := fun y ↦ ((hV (hsub y.property)).1.1.1).symm
      charts_cover := fun y ↦ (hV (hsub y.property)).2
      order := fun i ↦ hmatch b i
      nonzero_germ := by
        intro y hz
        obtain ⟨W,hW,hWo,hyW⟩ := mem_nhds_iff.mp hz
        have hWo' : IsOpen ((Subtype.val : U → X) '' W) := U.isOpen.isOpenMap_subtypeVal _ hWo
        have hne : ((Subtype.val : U → X) '' W).Nonempty := ⟨y.val,y,hyW,rfl⟩
        obtain ⟨z,hz,⟨v,hv,rfl⟩⟩ := hd.exists_mem_open hWo' hne
        have hv0 : g v.val = 0 := hW hv
        have hmain := hV (hsub v.property)
        have hpar : curveParameter b (p v.val) = 0 := by
          rw [hmain.1.1.1,hv0,zero_pow (fiberMultiplicity_pos hp hs b).ne']
        have he := (curveParameter_eq_zero_iff hmain.1.2).mp hpar
        exact hz ((fiberDivisorSection_zero_iff hp b v.val).mpr he) }
  exact ⟨U,hxU,isPreconnected_connectedComponentIn,A,H,fun _ ↦ rfl⟩

include hp hs hq hqclosed hf hmatch in
/-- Construct lift branches using a prescribed local power coordinate. -/
theorem exists_powerData_of_local_power (x : X) (g : X → ℂ)
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x)
    (hpow : ∀ᶠ y in 𝓝 x, curveParameter (p x) (p y) = g y ^ fiberMultiplicity hp hs (p x)) :
    ∃ (U : Opens X), x ∈ U ∧ IsPreconnected (U : Set X) ∧
      ∃ (b : B) (m : ℕ) (A : FiberPowerCharts q b) (H : FiberLiftPowerData E p A U m),
        ∀ y : U, H.coordinate y = g y.val := by
  obtain ⟨U,hx,hpre,A,H,hcoord⟩ := exists_powerData_of_local_power_at hp hs hq hqclosed hf hmatch x g hg hpow
  exact ⟨U,hx,hpre,p x,fiberMultiplicity hp hs (p x),A,H,hcoord⟩

include hp hs hq hqclosed hqsurj hf hmatch in
/-- A curve map with matching local multiplicities gives a covering by germs of local lifts. -/
theorem holomorphicLiftBase_covering_of_matchedMultiplicity :
    IsCoveringMap (holomorphicLiftBase E p q) ∧ Surjective (holomorphicLiftBase E p q) := by
  have hdata : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ IsPreconnected (U : Set X) ∧
      ∃ (b : B) (m : ℕ) (A : FiberPowerCharts q b), Nonempty (FiberLiftPowerData E p A U m) := by
    intro x
    obtain ⟨g,hg,_,_,hpow⟩ := primitiveFiber_local_power hp hs (p x) rfl
    obtain ⟨U,hx,hpre,b,m,A,H,_⟩ := exists_powerData_of_local_power hp hs hq hqclosed hf hmatch x g hg hpow
    exact ⟨U,hx,hpre,b,m,A,⟨H⟩⟩
  constructor
  · exact holomorphicLiftBase_isCovering_of_powerData hdata
  · intro x
    obtain ⟨U,hx,_,b,m,A,⟨H⟩⟩ := hdata x
    obtain ⟨i,hi⟩ := hqsurj b
    let r : {z : ℂ // z ^ m = 1} := ⟨1, by simp⟩
    exact ⟨holomorphicLiftGerm E p q U x hx (H.branchSection ⟨i,hi⟩ r),rfl⟩
end ComplexGeometry
