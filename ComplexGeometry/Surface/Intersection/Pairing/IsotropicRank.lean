module

public import ComplexGeometry.Surface.Intersection.Pairing.DisjointCurves
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection

/-!
# A lower bound on the second Betti number from an isotropic line
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module TauCeti Singular

open scoped ENat

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] {ι κ : Type*}
  (F : LineCocycle E X ι) (K : LineCocycle E X κ)
  {d : finrank ℂ E = 2}

private theorem independent_of_isotropic_pairing {R A : Type*} [CommRing R] [IsDomain R] [AddCommGroup A] [Module R A]
    (B : A →ₗ[R] A →ₗ[R] R) (f k : A) (hf : B f f = 0) (hk : B f k ≠ 0)
    (hk' : B k f ≠ 0) : LinearIndependent R ![f,k] := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro a ha i
  rw [Fin.sum_univ_two] at ha
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
  have he := congrArg (B f) ha
  rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul,
    hf, mul_zero, zero_add] at he
  have h₁ := (mul_eq_zero.mp he).resolve_right hk
  rw [h₁, zero_smul, add_zero] at ha
  have ht := congrArg (B k) ha
  rw [map_smul, map_zero, smul_eq_mul] at ht
  have h₀ := (mul_eq_zero.mp ht).resolve_right hk'
  fin_cases i
  · exact h₀
  · exact h₁

/-- Pairing with the isotropic class first detects the other coefficient.
The argument works in integral cohomology including torsion. -/
theorem LineCocycle.linearIndependent_eulerClasses_of_isotropic
    (hF : F.intersectionNumber d F = 0) (hK : F.intersectionNumber d K ≠ 0) :
    LinearIndependent ℤ ![F.eulerClass,K.eulerClass] := by
  exact independent_of_isotropic_pairing (surfaceIntersectionForm X d) F.eulerClass K.eulerClass
    hF hK (show K.intersectionNumber d F ≠ 0 by rw [intersectionNumber_comm]; exact hK)

theorem LineCocycle.two_le_secondBetti_of_isotropic
    (hF : F.intersectionNumber d F = 0) (hK : F.intersectionNumber d K ≠ 0) :
    2 ≤ bettiNumber X 2 := by
  let := finite_integralHomology_complex (E := E) (X := X) 2
  have hi := F.linearIndependent_eulerClasses_of_isotropic K hF hK
  have hu := hi.map' (surfaceDuality X d).toLinearMap
    (LinearMap.ker_eq_bot.mpr (surfaceDuality X d).injective)
  have hh : 2 ≤ (bettiNumber X 2).toNat := by
    rw [bettiNumber_toNat]
    simpa only [Fintype.card_fin] using hu.fintype_card_le_finrank
  have he : ((2 : ℕ) : ℕ∞) ≤ ((bettiNumber X 2).toNat : ℕ∞) := Nat.cast_le.mpr hh
  refine le_trans ?_ (ENat.natCast_toNat_le_self _)
  simpa only [Nat.cast_ofNat] using he

end ComplexGeometry
