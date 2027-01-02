module

public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
public import ComplexGeometry.Surface.Intersection.Pairing.SurfacePairing
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Integral expansions and comparison of pairings
-/

@[expose] public noncomputable section

open ComplexGeometry.Singular ComplexGeometry TauCeti Module AlgebraicTopology CategoryTheory TensorProduct
open scoped Manifold ContDiff TauCeti.ComplexManifold
namespace ComplexGeometry.SurfaceAnalysis.Betti
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M]
local notation "J" => 𝓘(ℝ,E)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

theorem lattice_pairs {R H : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup H] [Module R H] [Module.Finite R H]
    (p : LinearMap.BilinForm R H) (sur : Function.Surjective (pairingModTorsion p)) :
    ∃ x y : Fin (finrank R H) → H, ∀ i j,
      p (x i) (y j) = if i = j then 1 else 0 := by
  let B := Submodule.torsion R H
  let : Module.Free R (H ⧸ B) := Module.free_of_finite_type_torsion_free'
  have hdim : finrank R (H ⧸ B) = finrank R H :=
    finrank_quotient_eq_of_le_torsion (M':=B) le_rfl
  let w := Module.finBasisOfFinrankEq R (H ⧸ B) hdim
  choose a ha using fun i ↦ sur (w.coord i)
  choose x hx using fun i ↦ B.mkQ_surjective (a i)
  choose y hy using fun i ↦ B.mkQ_surjective (w i)
  refine ⟨x,y,fun i j ↦ ?_⟩
  rw [← pairingModTorsion_mk]
  change pairingModTorsion p (B.mkQ (x i)) (B.mkQ (y j)) = _
  rw [hx,hy,ha]
  rw [Module.Basis.coord_apply, w.repr_self]
  simp [Finsupp.single_apply]

variable (M) in
theorem integral_pairs (h : finrank ℂ E = 2) :
   ∃ x y : Fin (finrank ℤ (IntegralHomology M 2)) → IntegralHomology M 2, ∀ i j,
     surfacePairing M h (x i) (y j) = if i = j then 1 else 0 := by
  let := finite_integralHomology_complex (E:=E) (X:=M) 2
  exact lattice_pairs _ (surfacePairing_unimodular h).surjective

end ComplexGeometry.SurfaceAnalysis.Betti
