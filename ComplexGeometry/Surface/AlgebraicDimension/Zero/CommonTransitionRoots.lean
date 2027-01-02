module
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.CommonTransitionModels
public import ComplexGeometry.LineBundle.Exponential.IntegralTransitions
public import ComplexGeometry.Surface.Classification.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Roots of common integral transitions
-/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology ANNS.LineClass
namespace ComplexGeometry

/-- The prescribed negative exponential has the required integral power. -/
theorem signed_exp_transition_root (m : ℕ) (hm : 0 < m) (c : ℂ) (n : ℤ) :
    Complex.exp ((-c * (n : ℂ)) * period) =
      (Complex.exp ((-c * period) / (m : ℂ))) ^ ((m : ℤ) * n) := by
  rw [← Complex.exp_intCast_mul]
  congr 1
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  push_cast
  field_simp

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- The same positive integer and ordered cocycle give roots for all power transitions. -/
theorem IsClassVII.exists_common_root_transition_models (hVII : IsClassVII E X)
    (hb : bettiNumber X 2 = 0) :
    ∃ (b : Hs (GX (TopCat.of X) ℤ) 1)
      (U : X → Opens X) (_ : ∀ x, x ∈ U x) (hu : iSup U = ⊤)
      (z : A (GX (TopCat.of X) ℤ) U 1) (hz : d (GX (TopCat.of X) ℤ) U 1 z = 0)
      (m : ℕ), 0 < m ∧ kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz) = b ∧
      integralHolomorphicClass E X 1 b ≠ 0 ∧
      ∀ a : PicardGroup E X, ∃ (c : ℂ) (lam : ℂ) (L : LineCocycle E X X),
        lam = Complex.exp ((-c * period) / (m : ℂ)) ∧ lam ≠ 0 ∧
        L.picardClass = a ^ m ∧ L.domain = U ∧ L.indexAt = id ∧
        ∀ i j (x : (meet (X := TopCat.of X) U ![i,j] : Opens X)),
          L.factor i j x = lam ^ ((m : ℤ) * integralCechTransition z i j x) := by
  obtain ⟨b,U,hU,hu,z,hz,m,hm,hrep,hn,hall⟩ := hVII.exists_common_integral_transition_models hb
  refine ⟨b,U,hU,hu,z,hz,m,hm,hrep,hn,?_⟩
  intro a
  obtain ⟨c,L,hL,hdom,hidx,hfactor⟩ := hall a
  refine ⟨c,Complex.exp ((-c * period) / (m : ℂ)),L,rfl,Complex.exp_ne_zero _,hL,hdom,hidx,?_⟩
  intro i j x
  rw [hfactor, ← Complex.exp_intCast_mul]
  calc
    _ = Complex.exp ((-c * (integralCechTransition z i j x : ℂ)) * period) := by congr 1; ring
    _ = _ := signed_exp_transition_root m hm c _

end ComplexGeometry
