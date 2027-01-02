module
import ComplexGeometry.Fibration.BaseChange.MatchedFiberCover
import ComplexGeometry.Fibration.BaseChange.PowerBranchRegular
import ComplexGeometry.Surface.Elliptic.Period.LocalRegularFiberPower
import ComplexGeometry.Manifold.Covering.Lift.LiftValueSubmersion
import ComplexGeometry.Divisor.Reduced.ReducedMultiplicity
public import ComplexGeometry.Manifold.Covering.Lift.HolomorphicLiftGerms
public import ComplexGeometry.Manifold.Covering.Lift.LiftAtlas
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
import ComplexGeometry.Manifold.Open.OpenDifferential

/-! # Submersive lift evaluation over smooth fiber supports -/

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
  (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hqclosed : IsClosedMap q)
  (hf : ∀ b : B, (q ⁻¹' {b}).Finite)
  (hmatch : ∀ (b : B) (i : ↥(q ⁻¹' {b})),
    localMultiplicity q i.val = fiberMultiplicity hp hs b)
  (hπ : IsCoveringMap (holomorphicLiftBase E p q))
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (hc : ∀ b, IsConnected (p ⁻¹' {b}))
  (hsm : ∀ b, IsSmoothHypersurface ℂ E (p ⁻¹' {b}))

include hp hs hq hqclosed hf hmatch e hc hsm in
/-- With smooth connected fiber supports, evaluation of the lift covering is submersive. -/
theorem holomorphicLiftValue_submersive_of_smoothFibers :
    letI : ChartedSpace E (HolomorphicLiftSpace E p q) := liftAtlas E hπ.isLocalHomeomorph
    letI : IsManifold 𝓘(ℂ,E) ∞ (HolomorphicLiftSpace E p q) :=
      isManifold_liftAtlas hπ.isLocalHomeomorph
    ∀ y, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (holomorphicLiftValue E p q) y) := by
  let : ChartedSpace E (HolomorphicLiftSpace E p q) := liftAtlas E hπ.isLocalHomeomorph
  let : IsManifold 𝓘(ℂ,E) ∞ (HolomorphicLiftSpace E p q) := isManifold_liftAtlas hπ.isLocalHomeomorph
  intro y
  let x := y.base
  have hr : hypersurfaceRegularLocus E (p ⁻¹' {p x}) = p ⁻¹' {p x} := by
    ext z
    constructor
    · intro hz
      exact hz.1
    · intro hz
      exact ((hsm (p x)).slice z hz).mem_hypersurfaceRegularLocus e hz
  obtain ⟨g,hg,hg0,hgd,hnon,hpow⟩ := primitiveFiber_local_regular_power hp hs (p x) rfl e (hc (p x)) hr
  obtain ⟨U,hx,hpre,b,m,A,H,hcoord⟩ := exists_powerData_of_local_power hp hs hq hqclosed hf hmatch x g hg hpow
  let xu : U := ⟨x,hx⟩
  have hcoordEq : H.coordinate = g ∘ (Subtype.val : U → X) := funext hcoord
  have hsub := modelDifferential_openVal (E := E) U xu
  have hcg : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) H.coordinate xu) := by
    rw [hcoordEq]
    have hchain := mfderiv_comp xu (hg.mdifferentiableAt (by simp))
      ((contMDiff_subtypeVal (I := 𝓘(ℂ,E)) (U := U) (n := ∞) xu).mdifferentiableAt (by simp))
    have heq : modelDifferential E ℂ (g ∘ (Subtype.val : U → X)) xu = modelDifferential E ℂ g x := by
      have h := congrArg ContinuousLinearMap.toLinearMap hchain
      change modelDifferential E ℂ (g ∘ (Subtype.val : U → X)) xu =
        (modelDifferential E ℂ g x).comp (modelDifferential E E (Subtype.val : U → X) xu) at h
      simpa only [hsub, LinearMap.comp_id] using h
    change Surjective (modelDifferential E ℂ (g ∘ (Subtype.val : U → X)) xu)
    rw [heq]
    exact hgd
  obtain ⟨⟨i,ζ⟩,hbranch⟩ := H.branchGerm_surjective xu y.germ
  have hsrep : (holomorphicLiftSheaf E p q).presheaf.germ U y.base hx (H.branchSection i ζ) = y.germ := by
    rw [← H.branchGerm_apply xu (i,ζ)]
    exact hbranch
  have hsd : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (H.branchSection i ζ).val xu) := by
    rw [H.branchSection_val]
    exact H.branch_surjective_mfderiv xu i ζ hcg
  exact holomorphicLiftValue_surjective_of_germ p q hπ y U hx (H.branchSection i ζ) hsrep hsd
end ComplexGeometry
