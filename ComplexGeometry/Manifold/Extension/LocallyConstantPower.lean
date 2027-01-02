module
import ComplexGeometry.Manifold.Extension.RootRegularity
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Locally constant powers of nonvanishing functions
-/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
namespace ComplexGeometry

variable {Z : Type} [TopologicalSpace Z] {f : Z → ℂ} {m : ℕ}

/-- A continuous nonvanishing function with locally constant positive power is locally constant. -/
theorem isLocallyConstant_of_pow (hm : 0 < m) (hf : Continuous f)
    (hn : ∀ x, f x ≠ 0) (hp : IsLocallyConstant (fun x ↦ f x ^ m)) :
    IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_eventually_eq f).mpr
  intro x
  have h := isLocalDiffeomorphAt_pow (hn x) hm
  filter_upwards [hp.eventually_eq x,
    hf.continuousAt.eventually (h.localInverse.open_target.mem_nhds h.localInverse_mem_target)] with y hy hy'
  calc
    f y = h.localInverse (f y ^ m) := (h.localInverse_left_inv hy').symm
    _ = h.localInverse (f x ^ m) := by rw [hy]
    _ = f x := h.localInverse_left_inv h.localInverse_mem_target

end ComplexGeometry
