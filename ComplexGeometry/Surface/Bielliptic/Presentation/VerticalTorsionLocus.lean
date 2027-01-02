module

import ComplexGeometry.Torus.TranslationProjection
import ComplexGeometry.Fibration.RegularFiber.FiberHypersurface
import ComplexGeometry.Fibration.Connected.GeneralFibers
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# The vertical torsion locus as the fiber of a torus-valued map
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry



theorem isAnalyticHypersurface_vertical_torsion (L : Submodule ℤ ℂ) [DiscreteTopology L]
    {m : ℕ} (hm : 0 < m) :
    IsAnalyticHypersurface (ℂ × ℂ) {z : ℂ × ℂ | m • z.2 ∈ L} := by
  let T := AddAction.orbitRel.Quotient L ℂ
  let q : ℂ × ℂ → T := fun z ↦ translationProjection L ((m : ℂ) * z.2)
  have hq : ContMDiff 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ q :=
    (isLocalDiffeomorph_translationProjection L).contMDiff.comp
      (show ContDiff ℂ ∞ (fun z : ℂ × ℂ ↦ (m : ℂ) * z.2) from
        contDiff_const.mul contDiff_snd).contMDiff
  have he : {z : ℂ × ℂ | m • z.2 ∈ L} = q ⁻¹' {translationProjection L 0} := by
    ext z
    change m • z.2 ∈ L ↔ translationProjection L ((m : ℂ) * z.2) = translationProjection L 0
    rw [translationProjection_eq_iff L,sub_zero,nsmul_eq_mul]
  rw [he]
  have h : Infinite T := infinite_curve T
  obtain ⟨y,hy⟩ := exists_ne (translationProjection L 0)
  obtain ⟨t,rfl⟩ := Quotient.mk_surjective y
  have hn : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  apply isAnalyticHypersurface_fiber hq
  exact ⟨(0,(m : ℂ)⁻¹ * t),(congrArg (translationProjection L)
    (mul_inv_cancel_left₀ hn t)).trans_ne hy⟩

end ComplexGeometry
