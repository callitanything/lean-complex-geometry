module
import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveCechNonzero
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveCech
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Section.Compact
import ComplexGeometry.LineBundle.Tensor.Local
import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveCechGlue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# A normal frame from the first killed integral power
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module CategoryTheory Opposite
open scoped ContDiff Manifold Topology
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
namespace ComplexGeometry.LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {ι : Type*} {F : LineCocycle E X ι} {s : F.sections} {S : Set X}

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] in
/-- The local primitives restrict to the same nowhere-zero section of the
normal power selected by a first killing degree. -/
theorem IsReducedSection.exists_normal_frame_of_first_cech_primitive
    (dim : finrank ℂ E = 2) (hr : F.IsReducedSection s S)
    (hsm : IsSmoothHypersurface ℂ E S) (Y : CompactNormalization E S)
    (htor : (F.pullback Y.holomorphic).IsTorsion)
    (m : ℕ) (U : X → Opens X) (hU : ∀ x, x ∈ U x) (hu : iSup U = ⊤)
    (z : A (GX (TopCat.of X) ℤ) U 1) (hz : d (GX (TopCat.of X) ℤ) U 1 z = 0)
    (c : A (additiveSheaf ((F.power (m + 1 : ℕ)).moduleSheaf)) U 0)
    (hc : d (additiveSheaf ((F.power (m + 1 : ℕ)).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s (m + 1)) 1 z)
    (hprev : powerSectionCohomologyMap F s m 1
      ((moduleCohomologyEquiv 1 (trivialModuleIso E X)).symm
        (integralHolomorphicClass E X 1 (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz)))) ≠ 0) :
    ∃ t : ((F.power (m + 1 : ℕ)).pullback Y.holomorphic).sections,
      (∀ y, t.val y ≠ 0) ∧ ∀ (i : X) (y : Y.Source) (hy : Y.map y ∈ U i),
        t.val y = (show (F.power (m + 1 : ℕ)).sectionsOn (U i) from
          point (additiveSheaf ((F.power (m + 1 : ℕ)).moduleSheaf)).obj U c i le_rfl).val
            ⟨Y.map y,hy⟩ := by
  obtain ⟨t,ht⟩ := hr.exists_glued_normal_primitive Y (m + 1) (by omega) U hU z c hc
  obtain ⟨i,y,hy,hne⟩ := hr.exists_nonzero_cech_primitive_on_normalization dim hsm Y
    m U hu z hz c hc hprev
  have htne : t ≠ 0 := by
    intro hz0
    apply hne
    rw [← ht i y hy, hz0]
    rfl
  have htor' : ((F.power (m + 1 : ℕ)).pullback Y.holomorphic).IsTorsion := by
    rw [pullback_power, isTorsion_iff_isOfFinOrder, picardClass_power]
    exact ((isTorsion_iff_isOfFinOrder _).mp htor).zpow
  exact ⟨t,htor'.nowhere_zero htne,ht⟩

end ComplexGeometry.LineCocycle
