module

public import ComplexGeometry.Fibration.VerticalDivisor.VerticalCanonicalImage
public import ComplexGeometry.Fibration.Evaluation.Floor.RemainderClass
public import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
public import ComplexGeometry.Curve.Picard.Pullback

/-!
# Splitting a trivial canonical power into its two factors

Direct image identifies the base factor with the structure sheaf.
The remaining line is then trivial by the canonical class comparison.
-/

public section

open CategoryTheory Opposite Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u : L.sections}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  [SecondCountableTopology M] (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  [T1Space B] {q : B → ℚ} (h : ∀ b, HasFibreRatioAt hp u b (q b))
  {ν : Type*} (A : LineCocycle ℂ B ν)
  (hK : (canonicalLine E M).picardClass = (A.pullback hp).picardClass * L.picardClass)
  (k : ℕ)

include e hconn hK in
theorem trivial_factors_of_trivial_canonical_power
    (ht : ((canonicalLine E M).power k).IsTrivial) :
    ((A.power k).tensor (CurveDivisor.line (floorDivisor ho hpr.isClosedMap hs h k))).IsTrivial ∧
      (floorRemainderLine ho hpr.isClosedMap hs h k).IsTrivial := by
  have hpic : ((A.pullback hp).tensor L).picardClass = (canonicalLine E M).picardClass := by
    rw [picardClass_tensor, hK]
  obtain ⟨φ⟩ := (picardClass_eq_iff _ _).mp hpic
  obtain ⟨ψ⟩ := (((canonicalLine E M).power k).isTrivial_iff_iso).mp ht
  let qiso : ((trivial ℂ B).pullback hp).Iso (trivial E M) := isoOfFactorEq _ _ (by
    intro x
    filter_upwards [] with y
    rfl)
  let P := (A.power k).tensor (CurveDivisor.line (floorDivisor ho hpr.isClosedMap hs h k))
  let I : P.moduleSheaf ≅ (trivial ℂ B).moduleSheaf :=
    verticalCanonicalImageIso e hp ho hs hpr hconn h A φ k ≪≫
      (holomorphicPushforward hp).mapIso (ψ.symm.trans qiso.symm).moduleIso ≪≫
      ((trivial ℂ B).curvePullbackDirectImageIso e hp ho hs hpr hconn).symm
  let θ : P.Iso (trivial ℂ B) := (isoEquivModuleIso P (trivial ℂ B)).symm I
  have hP : P.IsTrivial := P.isTrivial_iff_iso.mpr ⟨θ.symm⟩
  refine ⟨hP, ?_⟩
  apply (picardClass_eq_one_iff _).mp
  rw [← canonical_power_picardClass_eq_remainder ho hpr.isClosedMap hs h k A hK hP]
  exact (picardClass_eq_one_iff _).mpr ht

end ComplexGeometry.LineCocycle
