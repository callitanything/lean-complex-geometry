module

import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormCocycle
public import ComplexGeometry.Manifold.UpperHalfPlane.UpperAtlasPeriod
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import ComplexGeometry.Manifold.OneForm.Cohomology.ClosedOneForm
public import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormPeriod

/-!
# The closed real one-form of an upper half-plane atlas

In each branch take the real differential of the logarithm of the
imaginary part. The period of this smooth form on integral singular
homology is exactly the character computed by the developing map.
-/

@[expose] public noncomputable section

open Function Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

namespace UpperAtlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]
  [ChartedSpace E M] (D : UpperAtlas 𝓘(ℂ,E) M) {i x : M}

def logBranch (i x : M) : ℝ := Real.log (D.w i x).im

def logForm : RealOneForm E M := fun x ↦ mvfderiv 𝓘(ℝ,E) (D.logBranch x) x

theorem logBranch_smooth (hx : x ∈ D.domain i) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ (D.logBranch i) x := by
  have h : ContDiffAt ℝ ∞ (fun z : ℂ ↦ Real.log z.im) (D.w i x) :=
    Complex.imCLM.contDiff.contDiffAt.log (D.pos _ _ hx).ne'
  exact h.contMDiffAt.comp x (contMDiffAt_real (D.holomorphic _ _ hx))

theorem logForm_eq (hx : x ∈ D.domain i) :
    D.logForm x = mvfderiv 𝓘(ℝ,E) (D.logBranch i) x := by
  let r := Real.log (D.change x i x).a
  have he : D.logBranch x =ᶠ[𝓝 x] (fun _ ↦ r) + D.logBranch i := by
    filter_upwards [D.change_germ (D.mem x) hx,(D.isOpen i).eventually_mem hx] with y hy hy'
    unfold logBranch
    rw [hy]
    exact RealUpperAffine.act_log _ (D.pos _ _ hy')
  exact RealOneForm.deriv_eq_of_const_add (r := r) (D.logBranch_smooth hx) he

theorem hasPrimitiveAt_logBranch (hx : x ∈ D.domain i) :
    D.logForm.HasPrimitiveAt (D.logBranch i) x := by
  filter_upwards [(D.isOpen i).eventually_mem hx] with y hy
  exact ⟨D.logBranch_smooth hy,(D.logForm_eq hy).symm⟩

theorem locallyExact_logForm : D.logForm.LocallyExact :=
  fun x ↦ ⟨_,D.hasPrimitiveAt_logBranch (D.mem x)⟩

theorem closed_logForm [IsManifold 𝓘(ℂ,E) ∞ M] : D.logForm.Closed := by
  let := isManifold_real E M
  exact D.locallyExact_logForm.closed

theorem potential_primitiveAlong : D.logForm.PrimitiveAlong D.proj D.potential := by
  intro z
  obtain ⟨r,hr⟩ := D.potential_local z (D.mem _)
  exact ⟨_,(D.hasPrimitiveAt_logBranch (D.mem _)).const_add r,hr⟩

theorem isPeriod_logForm [PathConnectedSpace M] : D.logForm.IsPeriod D.logPeriod :=
  RealOneForm.IsPeriod.of_cover D.quotient.surjective D.potential_primitiveAlong D.isCoverPeriod

theorem exact_logForm_iff [IsManifold 𝓘(ℂ,E) ∞ M] [PathConnectedSpace M] :
    D.logForm.Exact ↔ D.logPeriod = 0 := by
  let := isManifold_real E M
  rw [RealOneForm.exact_iff_isPeriod_zero]
  exact ⟨fun h ↦ D.isPeriod_logForm.unique h,fun h ↦ h ▸ D.isPeriod_logForm⟩

end UpperAtlas

end ComplexGeometry
