module

public import ComplexGeometry.Fibration.VerticalDivisor.VerticalOrder
import ComplexGeometry.Divisor.Residual.ResidualInclusion
import ComplexGeometry.Manifold.Canonical.Section.PowerRestriction

/-!
# Uniqueness of the whole-fiber order

Compare two residual factorizations on a smaller tube.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p}
  {t : HolomorphicFunction ℂ B} {b : B}
  {r : B → ℕ}

theorem IsResidual.eq_of_pow_smul_eq {m n : ℕ} (hu : IsResidual T u)
    (hv : IsResidual T v) (hd : Dense {x | T x ≠ 0})
    (he : (T ^ m) • u = (T ^ n) • v) : m = n := by
  have hlt : ∀ (a b : ℕ) (x y : L.sections), IsResidual T x →
      (T ^ a) • x = (T ^ b) • y → ¬ a < b := by
    intro a b x y hx hxy hab
    let k := b - a - 1
    have hb : b = a + (k + 1) := by dsimp [k]; omega
    have hd' : Dense {z | (T ^ a) z ≠ 0} := hd.mono (fun z hz ↦ pow_ne_zero a hz)
    have hcancel : x = T • ((T ^ k) • y) := by
      apply smul_injective_of_dense hd'
      calc
        (T ^ a) • x = (T ^ b) • y := hxy
        _ = (T ^ a) • (T • ((T ^ k) • y)) := by
          rw [hb, pow_add, pow_succ]
          simp only [mul_smul]
          rw [smul_comm (T ^ k) T]
    exact hx.maximal (scalarSection_divides_iff.mpr ⟨_, hcancel⟩)
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (hlt n m v u hv he.symm)
  · exact Nat.le_of_not_gt (hlt m n u v hu he)

theorem HasVerticalOrderAt.unique {m n : ℕ} (h : HasVerticalOrderAt hp u b m)
    (h' : HasVerticalOrderAt hp u b n) (ho : IsOpenMap p) : m = n := by
  obtain ⟨U, hbU, hchart, t, ht, htval, w, hw, hres⟩ := h
  obtain ⟨V, hbV, hVU, t', ht', htval', w', hw', hres'⟩ := h'.exists_on ho hbU
  let A := fiberTube hp.continuous U
  let C := fiberTube hp.continuous V
  have i : C ≤ A := fun x hx ↦ hVU hx
  have he : holomorphicPullback (contMDiff_tubeProjection hp V) t' =
      holomorphicPullback (contMDiff_inclusion i)
        (holomorphicPullback (contMDiff_tubeProjection hp U) t) := by
    ext x
    change t' ⟨p x.val, x.property⟩ = t ⟨p x.val, i x.property⟩
    rw [htval', htval]
  have hi : ∀ x : A, holomorphicPullback (contMDiff_tubeProjection hp U) t x = 0 →
      x.val ∈ C := by
    intro x hx
    have hz := (ht.eq_zero_iff (tubeProjection hp.continuous U x)).mp hx
    change p x.val ∈ V
    have hz' : p x.val = b := congrArg Subtype.val hz
    rw [hz']
    exact hbV
  have hresV := hres.restrictSections (dense_parameter_on_tube hp ho ht) i hi
  have hresV' : IsResidual (holomorphicPullback (contMDiff_tubeProjection hp V) t')
      (L.restrictSections i w) := by rw [he]; exact hresV
  have hwV : L.toOpen C u =
      (holomorphicPullback (contMDiff_tubeProjection hp V) t' ^ m) •
        L.restrictSections i w := by
    apply Subtype.ext
    funext x
    have hh := congrFun (congrArg Subtype.val hw) ⟨x.val, i x.property⟩
    simpa [sections_smul_apply, he] using hh
  exact IsResidual.eq_of_pow_smul_eq hresV' hres'
    (dense_parameter_on_tube hp ho ht') (hwV.symm.trans hw')

end ComplexGeometry.LineCocycle
