module

public import ComplexGeometry.Fibration.BaseChange.Parameter.RootSectionRatio

/-!
# The fibers of a root coordinate away from zero
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle.Root

variable {E : Type*} {M ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
  {n : ℕ} {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (v : L.sections)

theorem existsUnique_sectionRatio (x : M) (z : ℂ) (hz : z ≠ 0)
    (h : z ^ n = v.val x ^ n / s.val x) :
    ∃! r : L.Root s hn hs, r.base = x ∧ sectionRatio v r = z := by
  have hv : v.val x ≠ 0 := by
    intro hv
    have hzpow : z ^ n = 0 := by simpa [hv, zero_pow hn.ne'] using h
    exact (pow_ne_zero n hz) hzpow
  have heq : (v.val x / z) ^ n = s.val x := by
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero n hz)).2
    calc
      v.val x ^ n = z ^ n * s.val x := ((eq_div_iff (hs x)).mp h).symm
      _ = s.val x * z ^ n := mul_comm _ _
  let r : L.Root s hn hs := ⟨x, v.val x / z, heq⟩
  refine ⟨r, ⟨rfl, ?_⟩, ?_⟩
  · change v.val x / (v.val x / z) = z
    field_simp
  · intro q hq
    apply Root.ext hq.1
    have hratio : v.val q.base = z * q.value :=
      (div_eq_iff q.value_ne_zero).mp hq.2
    change q.value = v.val x / z
    apply (eq_div_iff hz).2
    rw [hq.1] at hratio
    calc
      q.value * z = z * q.value := mul_comm _ _
      _ = v.val x := hratio.symm

end LineCocycle.Root

end ComplexGeometry
