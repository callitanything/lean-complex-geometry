module

public import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
import Mathlib.Analysis.Complex.Polynomial.Basic
public import ComplexGeometry.Manifold.Canonical.Cover.Root
import ComplexGeometry.Manifold.Canonical.Ring.Torsion
import ComplexGeometry.Manifold.Canonical.Section.PowerDescent
import ComplexGeometry.Manifold.Canonical.Section.PowerIdentity

/-!
# Lifts to the canonical cover

For a local biholomorphism, a volume form whose power is the pullback of
the chosen frame defines a lift by transporting it through the derivative.
On a compact connected domain any volume form can be rescaled to have this
power, by constancy of the ratio.
-/

@[expose] public noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
  {s : canonicalPower E M n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {π : X → M}

namespace HasLocalSheets

/-- Transport of a coefficient from upstairs, expressed in a pair of fixed charts. -/
theorem value_in_chart (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π)
    {p x : X} {q : M} (hx : x ∈ (chartAt E p).source) (hy : π x ∈ (chartAt E q).source)
    (m : ℤ) (g : X → ℂ) :
    transition E (π x) q (π x) ^ m * value E π m g x =
      powerCoeff E m g p x / mapJacobian E π p q x ^ m := by
  have hJ := mapJacobian_ne_zero (hπ x) hx hy
  have hj := mapJacobian_ne_zero (hπ x) (mem_chart_source E x) (mem_chart_source E (π x))
  have he := powerCoeff_powerPullback (hπ x).contMDiffAt hx hy m (fun _ ↦ value E π m g x)
  simp only [powerCoeff, powerPullback, value, mul_div_cancel₀ _ (zpow_ne_zero m hj)] at he
  rw [eq_div_iff (zpow_ne_zero m hJ), mul_comm]
  exact he.symm

end HasLocalSheets

namespace CanonicalRoot

variable {g : X → ℂ} (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π)
  (he : g ^ n = powerPullback E π n s.val)

/-- Transport a root of the pulled-back frame to the canonical bundle of the base. -/
def lift (hn : 0 < n) (hs : ∀ x, s.val x ≠ 0) (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π)
    (he : g ^ n = powerPullback E π n s.val) (x : X) : CanonicalRoot s hn hs where
  base := π x
  value := HasLocalSheets.value E π 1 g x
  equation := by
    have hJ := mapJacobian_ne_zero (hπ x) (mem_chart_source E x) (mem_chart_source E (π x))
    have hx : g x ^ n = mapJacobian E π x (π x) x ^ n * s.val (π x) := by
      simpa only [Pi.pow_apply, powerPullback, zpow_natCast] using congrFun he x
    rw [HasLocalSheets.value, zpow_one, div_pow, hx, mul_div_cancel_left₀ _ (pow_ne_zero _ hJ)]

@[simp] theorem base_lift (x : X) : (lift hn hs hπ he x).base = π x := rfl

variable [FiniteDimensional ℂ E]

theorem continuous_lift (hg : g ∈ canonicalPower E X 1) :
    Continuous (lift hn hs hπ he) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hx := mem_chart_source E x
  have hy := mem_chart_source E (π x)
  apply (continuousAt_iff (p := π x) hy).mpr
  refine ⟨hπ.contMDiff.continuous.continuousAt, ?_⟩
  have hJ := contMDiffAt_mapJacobian (hπ x).contMDiffAt hx hy
  have h := (hg x).continuousOn.continuousAt ((chartAt E x).open_source.mem_nhds hx)
  apply (h.div hJ.continuousAt (mapJacobian_ne_zero (hπ x) hx hy)).congr_of_eventuallyEq
  filter_upwards [(chartAt E x).open_source.mem_nhds hx,
    hπ.contMDiff.continuous.continuousAt.preimage_mem_nhds
      ((chartAt E (π x)).open_source.mem_nhds hy)] with y hyx hyy
  simpa only [zpow_one] using! HasLocalSheets.value_in_chart hπ hyx hyy 1 g


/-- Rescale a volume form to an exact root of the given frame upstairs. -/
theorem exists_root_pullback [CompactSpace X] [PreconnectedSpace X] (hn : 0 < n)
    (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) (hX : canonicalOrder E X = 1)
    (s : canonicalPower E M n) :
    ∃ g ∈ canonicalPower E X 1, g ^ n = powerPullback E π n s.val := by
  obtain ⟨w, hw, hw0⟩ := mem_trivialDegrees_iff.mp ((canonicalOrder_eq_one_iff E X).mp hX)
  have hpow : w ^ n ∈ canonicalPower E X n := by
    simpa using pow_mem_canonicalPower hw n
  obtain ⟨c, hc⟩ := proportional_to_frame (powerPullback_mem hπ s.property) hpow
    (fun x ↦ pow_ne_zero _ (hw0 x))
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq c hn
  refine ⟨a • w, (canonicalPower E X 1).smul_mem a hw, ?_⟩
  rw [← hc]
  funext x
  simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, mul_pow, ha]

theorem exists_continuous_lift [CompactSpace X] [PreconnectedSpace X]
    (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) (hX : canonicalOrder E X = 1) :
    ∃ u : X → CanonicalRoot s hn hs, Continuous u ∧ base ∘ u = π := by
  obtain ⟨w, hw, hw'⟩ := exists_root_pullback hn hπ hX s
  exact ⟨lift hn hs hπ hw', continuous_lift hπ hw' hw, rfl⟩

end CanonicalRoot
end ComplexGeometry
