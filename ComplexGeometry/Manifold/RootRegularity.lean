module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Regularity of a continuous branch of an unramified root

A continuous root of a holomorphic function is holomorphic at every point
where the function does not vanish.
-/

public section

open scoped Manifold ContDiff Topology

namespace ComplexGeometry

theorem isLocalDiffeomorphAt_pow {z : ℂ} (hz : z ≠ 0) {n : ℕ} (hn : 0 < n) :
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun w : ℂ ↦ w ^ n) z := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hd : (n : ℂ) * z ^ (n - 1) ≠ 0 := mul_ne_zero hn0 (pow_ne_zero _ hz)
  have hd' := (hasDerivAt_pow n z).hasFDerivAt_equiv hd
  have hf : ContDiffAt ℂ ω (fun w : ℂ ↦ w ^ n) z := (contDiff_id.pow n).contDiffAt
  let p := hf.toOpenPartialHomeomorph (fun w : ℂ ↦ w ^ n) hd' (by simp)
  have hpinv : ContDiffAt ℂ ω p.symm (z ^ n) := hf.to_localInverse hd' (by simp)
  obtain ⟨u, hu, hsu⟩ := hpinv.contDiffOn (m := ∞) (by simp) (by simp)
  obtain ⟨v, hvu, hv, hzv⟩ := mem_nhds_iff.mp hu
  let q := (p.symm.restrOpen v hv).symm
  have htarget : z ^ n ∈ p.target := hf.image_mem_toOpenPartialHomeomorph_target hd' (by simp)
  have hsource : z ∈ q.source := by
    change z ∈ (p.symm.restrOpen v hv).target
    have hmem := (p.symm.restrOpen v hv).map_source ⟨htarget, hzv⟩
    have hpz : p.symm (z ^ n) = z := hf.localInverse_apply_image hd' (by simp)
    simpa [hpz] using hmem
  let Φ : PartialDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ℂ ℂ ∞ :=
    { toPartialEquiv := q.toPartialEquiv
      open_source := q.open_source
      open_target := q.open_target
      contMDiffOn_toFun := by
        apply contMDiffOn_iff_contDiffOn.mpr
        change ContDiffOn ℂ ∞ (fun w : ℂ ↦ w ^ n) q.source
        exact (contDiff_id.pow n).contDiffOn
      contMDiffOn_invFun := by
        apply contMDiffOn_iff_contDiffOn.mpr
        change ContDiffOn ℂ ∞ p.symm q.target
        apply hsu.mono
        intro y hy
        apply hvu
        exact hy.2 }
  exact Φ.isLocalDiffeomorphAt _ _ _ hsource

theorem contMDiffAt_of_pow {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} {x : M} {n : ℕ}
    (hn : 0 < n) (hf : ContinuousAt f x) (hx : f x ≠ 0)
    (hh : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun y ↦ f y ^ n) x) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f x := by
  have hp := isLocalDiffeomorphAt_pow hx hn
  have hi := hp.contMDiffAt_localInverse.comp x hh
  apply hi.congr_of_eventuallyEq
  filter_upwards [hf.preimage_mem_nhds
    (hp.localInverse.open_target.mem_nhds hp.localInverse_mem_target)] with y hy
  exact (hp.localInverse_left_inv hy).symm

end ComplexGeometry
