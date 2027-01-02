module
import ComplexGeometry.Surface.AlgebraicDimension.Zero.CommonTransitionRoots
public import ComplexGeometry.LineBundle.Section.Power.IntegralFrameTransition
public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Section.Power.CompatibleFrameCover
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Flat frames with a common integral transition cocycle
-/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology ANNS.LineClass
namespace ComplexGeometry
open LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] {ι : Type*}

/-- Every line admits locally constant frames whose positive powers are controlled by one common integral cocycle. -/
theorem IsClassVII.exists_common_flat_frames (hVII : IsClassVII E X)
    (hb : bettiNumber X 2 = 0) :
    ∃ (b : Hs (GX (TopCat.of X) ℤ) 1)
      (U : X → Opens X) (_ : ∀ x, x ∈ U x) (hu : iSup U = ⊤)
      (z : A (GX (TopCat.of X) ℤ) U 1) (hz : d (GX (TopCat.of X) ℤ) U 1 z = 0)
      (m : ℕ), 0 < m ∧ kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz) = b ∧
      integralHolomorphicClass E X 1 b ≠ 0 ∧
      ∀ L : LineCocycle E X ι, ∃ (c lam : ℂ) (V : X → Opens X)
        (_ : ∀ i, i ∈ V i) (hVU : ∀ i, V i ≤ U i) (t : ∀ i, L.sectionsOn (V i)),
        lam = Complex.exp ((-c * period) / (m : ℂ)) ∧ lam ≠ 0 ∧
        (∀ i (y : V i), (t i).val y ≠ 0) ∧
        ∀ i j, IsLocallyConstant (frameTransition L t i j) ∧
          ∀ y : (V i ⊓ V j : Opens X),
            frameTransition L t i j y ^ m =
              lam ^ ((m : ℤ) * refinedIntegralTransition U V hVU z i j y) := by
  obtain ⟨b,U,hU,hu,z,hz,m,hm,hrep,hn,hmodels⟩ := hVII.exists_common_root_transition_models hb
  refine ⟨b,U,hU,hu,z,hz,m,hm,hrep,hn,?_⟩
  intro L
  obtain ⟨c,lam,K,hlam,hlam0,hK,hdom,_,hmodel⟩ := hmodels L.picardClass
  have hp : (L.power m).picardClass = L.picardClass ^ m := by
    simpa only [zpow_natCast] using L.picardClass_power m
  obtain ⟨e⟩ := (picardClass_eq_iff (L.power m) K).mp (hp.trans hK.symm)
  obtain ⟨V,hV,hVU,t,ht⟩ := L.exists_power_compatible_frame_cover K hm e U hU hdom
  refine ⟨c,lam,V,hV,hVU,t,hlam,hlam0,(fun i y ↦ (ht i y).1),?_⟩
  intro i j
  exact ⟨frameTransition_locallyConstant L K hm e U V hdom hVU t ht z lam hmodel i j,
    frameTransition_pow_integral L K e U V hdom hVU t ht z lam hmodel i j⟩

end ComplexGeometry
