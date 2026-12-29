module

public import ComplexGeometry.Surface.Fibration.Ramification.Fibre
public import ComplexGeometry.Surface.Elliptic.Vertical.ExcessCancellation
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveFibreEquation

/-!
# Cancelling all repeated factors of the fibre differential
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p)
  (e : E ≃ₗ[ℂ] ℂ × ℂ)

/-- The identity holds on a neighbourhood, including points where
the coefficient multiplying the vector vanishes. -/
theorem exists_fibreRamification_cancellation (x : X) :
    let R := fibreRamificationLine hp hs (p x)
    ∃ W : X → E, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ W x ∧
      (x ∈ hypersurfaceRegularLocus E (p ⁻¹' {p x}) → W x ≠ 0) ∧
      ∀ᶠ y in 𝓝 x, R.coeff (fibreRamificationSection hp hs (p x)).val (R.indexAt x) y • W y =
        surfaceVector e (chartDifferential E ℂ (curveParameter (p x) ∘ p) x y) := by
  let b := p x
  let L := primitiveFibreLine hp hs b
  let v := L.coeff (primitiveFibreSection hp hs b).val (L.indexAt x)
  have hv : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ v x :=
    L.mem_sections_iff_at_index.mp (primitiveFibreSection hp hs b).property x
  obtain ⟨a,ha,ha₀,ht⟩ := exists_unit_primitiveFibreEquation hp hs (x := x) (b := b) rfl
  let n := fibreMultiplicity hp hs b - 1
  have ht' : curveParameter b ∘ p =ᶠ[𝓝 x] fun y ↦ a y * v y ^ (n+1) := by
    rw [show n+1 = fibreMultiplicity hp hs b from Nat.sub_add_cancel (fibreMultiplicity_pos hp hs b)]
    exact ht
  let D := IsCompactDivisor.of_surjective_fibre hp b hs
  let := D.finite.fintype
  obtain ⟨W,hW,h₀,he⟩ := D.exists_excess_cancellation e ha ha₀
    (h := fun _ ↦ 1) contMDiffAt_const one_ne_zero n
  refine ⟨W,hW,?_,?_⟩
  · rw [fibreDivisor_support] at h₀
    exact h₀
  filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x),
    he, ht'.eventually_nhds, eventually_contMDiffAt_scalar ha,
    eventually_contMDiffAt_scalar hv] with y hy hey hty hay hvy
  rw [fibreRamification_coeff, mul_smul]
  change v y ^ n • (D.excessLine.coeff D.excessSection.val (D.excessLine.indexAt x) y • W y) =
    surfaceVector e (chartDifferential E ℂ (curveParameter b ∘ p) x y)
  rw [hey, chartDifferential_mul_pow_succ hy hay hvy n hty, map_smul,
    dividedSurfaceVector, inv_one, one_smul]

end ComplexGeometry
