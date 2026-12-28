module

public import ComplexGeometry.Fibration.Sphere.Canonical.Period

/-!
# Exact canonical order in the torsion case

The multiples of the canonical order are precisely the degrees
admitting a section. The floor calculation determines their period.
-/

public section

open CategoryTheory Opposite Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open CurveDivisor LineCocycle
open scoped Classical

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {p : M → RiemannSphere}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {t : HolomorphicFunction ℂ RiemannSphere} {b : RiemannSphere}
  [SecondCountableTopology M] (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  {q : RiemannSphere → ℚ} (h : ∀ b, HasFibreRatioAt hp u b (q b))
  {ν : Type*} (A : LineCocycle ℂ RiemannSphere ν)
  (hK : (canonicalLine E M).picardClass = (A.pullback hp).picardClass * L.picardClass)
  {d : ℤ} (hA : A.picardClass = hyperplane.picardClass ^ d)
  (k : ℕ)

variable [T2Space M] [ConnectedSpace M]

include e hconn hK hA in
omit [T2Space M] in
theorem canonicalOrder_of_zero_degree
    (hd : rationalDegree (ratioDivisor ho hpr.isClosedMap hs h) d = 0)
    (ht : (canonicalLine E M).IsTorsion) :
    canonicalOrder E M = commonDenominator (ratioDivisor ho hpr.isClosedMap hs h) := by
  let _ : CompactSpace M := ⟨by simpa using hpr.isCompact_preimage isCompact_univ⟩
  have hpos : 0 < canonicalOrder E M := (isTorsion_canonicalLine_iff E M).mp ht
  have hper (n : ℕ) : (canonicalOrder E M ∣ n) ↔
      commonDenominator (ratioDivisor ho hpr.isClosedMap hs h) ∣ n := by
    have hf := finrank_canonicalPower_of_order E M hpos (n : ℤ)
    have hp' := plurigenus_of_zero_degree e hp ho hs hpr hconn h A hK hA n hd
    change plurigenus E M n = _ at hf
    simp only [Int.natCast_dvd_natCast] at hf
    rw [hp'] at hf
    split at hf <;> split at hf <;> simp_all
  apply Nat.dvd_antisymm
  · exact (hper _).mpr dvd_rfl
  · exact (hper _).mp dvd_rfl

end ComplexGeometry.RiemannSphere
