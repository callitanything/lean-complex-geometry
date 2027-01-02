module

import ComplexGeometry.Fibration.Sphere.Rank.FirstValueExt
public import ComplexGeometry.Sheaf.Support.PointSupport
import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue

/-!
# The first holomorphic higher direct image has no sections supported at one point
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hsurj hc

set_option backward.isDefEq.respectTransparency false in
theorem hasNoPointSections_holomorphicFirstDirectImage_sphere :
    HolomorphicModule.HasNoPointSections (holomorphicFirstDirectImage hp) := by
  classical
  let K : Set RiemannSphere := p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)}
  have hK : K.Finite := finite_criticalValues_curve hp hp.continuous.isClosedMap
  obtain ⟨b, hb⟩ := hK.exists_notMem
  obtain ⟨x, hx⟩ := hsurj b
  have hsur : Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := by
    by_contra hn
    exact hb ⟨x, hn, hx⟩
  let f : E →ₗ[ℂ] ℂ := (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x).toLinearMap
  let F := LinearMap.ker f
  have hf : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsur
  have hdim : Module.finrank ℂ E = Module.finrank ℂ (F × ℂ) := by
    have hr := LinearMap.finrank_range_add_finrank_ker f
    rw [hf, finrank_top, Module.finrank_self] at hr
    rw [Module.finrank_prod, Module.finrank_self]
    exact hr.symm.trans (Nat.add_comm _ _)
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hdim
  intro a s hs
  let S : Set RiemannSphere := insert a K
  have hS : S.Finite := hK.insert a
  have hd : ∀ x, p x ∉ S → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := by
    intro y hy
    by_contra hn
    exact hy (Set.mem_insert_of_mem a ⟨y, hn, rfl⟩)
  let z := (moduleCohomologyZero (holomorphicFirstDirectImage hp)).symm s
  have hz : z = 0 := by
    apply holomorphicFirstValue_ext_sphere hp hS hd e hsurj hc
    intro c hcs
    let A := regularFiberAtlas e hp c (fun y hy ↦ hd y (hy.symm ▸ hcs))
    let : ChartedSpace F ↥(p ⁻¹' {c}) := A.chartedSpace
    let V : Opens RiemannSphere := ⟨{a}ᶜ, isOpen_compl_singleton⟩
    have hV : c ∈ V := by
      change c ≠ a
      intro hca
      apply hcs
      exact hca ▸ Set.mem_insert a K
    apply holomorphicFirstValue_eq_of_res_eq hp A.contMDiff_val (fun y ↦ y.property) hV
    have hs' := hs V (by simp [V])
    change Oka.Transfer.rst _ (show V ≤ ⊤ from le_top) s = 0 at hs'
    change Oka.Transfer.rst _ (show V ≤ ⊤ from le_top)
      ((moduleCohomologyZero _).symm.symm ((moduleCohomologyZero _).symm s)) = _
    have he := (moduleCohomologyZero (holomorphicFirstDirectImage hp)).apply_symm_apply s
    rw [AddEquiv.symm_symm, he]
    simpa using hs'
  apply (moduleCohomologyZero (holomorphicFirstDirectImage hp)).symm.injective
  have hzero := (moduleCohomologyZero (holomorphicFirstDirectImage hp)).symm.map_zero
  rw [hzero]
  exact hz

end ComplexGeometry
