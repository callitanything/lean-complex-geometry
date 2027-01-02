module

import ComplexGeometry.Sheaf.Fiber.Reduced.SmoothFiberScalar
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame

/-!
# Linear equations for relations among evaluations of direct image sections
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module DirectImage

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (b : B)
  {U : Opens B} (hb : b ∈ U) [ChartedSpace ℂ ↥(p ⁻¹' {b})]
  (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ, E) ∞ (Subtype.val : ↥(p ⁻¹' {b}) → M))

set_option backward.isDefEq.respectTransparency false in
theorem holomorphicFirstGerm_relation_iff {I J : Type} [Fintype I] [Fintype J]
    {s : J → HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) U}
    (hs : LinearIndependent ℂ (fun j ↦
      (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hb (s j)))
    {v : I → HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) U}
    {f : I → J → HolomorphicFunction ℂ U}
    (hf : ∀ i, (∑ j, f i j • s j) = v i) (z : I → ℂ) :
    (∑ i, z i • (holomorphicFirstGerm hp hi (b := b)
      (fun x ↦ x.property)).app hb (v i)) = 0 ↔ ∀ j, (∑ i, z i * f i j ⟨b,hb⟩) = 0 := by
  let ev := (holomorphicFirstGerm hp hi (b := b) (fun x ↦ x.property)).app hb
  have he (i : I) : z i • ev (v i) = ∑ j, (z i * f i j ⟨b,hb⟩) • ev (s j) := by
    rw [← hf i, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show ev (f i j • s j) = f i j ⟨b,hb⟩ • ev (s j) from
        holomorphicFirstGerm_smul hp b hb hi _ _, smul_smul]
  change (∑ i, z i • ev (v i)) = 0 ↔ _
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  exact ⟨Fintype.linearIndependent_iff.mp hs _, fun h ↦ by simp [h]⟩

end ComplexGeometry
