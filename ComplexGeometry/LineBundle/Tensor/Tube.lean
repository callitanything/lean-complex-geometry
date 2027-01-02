module

public import ComplexGeometry.LineBundle.Tensor.Map
import ComplexGeometry.Fibration.Tube.Section.TubeMap
import ComplexGeometry.LineBundle.Sheaf.Basic
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube

/-!
# A direct image comparison remains bijective after twisting

Use one frame of the base line around each point, then glue.
-/

public section

open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E F M B ι κ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace B] [ChartedSpace F B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ p)
  (A : LineCocycle F B ν) {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  (a : L.Hom K) (ha : ∀ U : Opens B, Bijective (a.mapOn (fiberTube hp.continuous U)))

include ha in
theorem Hom.bijective_mapOn_tensorLeft_pullback (U : Opens B) :
    Bijective ((a.tensorLeft (A.pullback hp)).mapOn (fiberTube hp.continuous U)) := by
  apply (a.tensorLeft (A.pullback hp)).bijective_mapOn_tube_of_basis hp.continuous
  intro W b hb
  let V : Opens B := W ⊓ A.domain (A.indexAt b)
  have hbV : b ∈ V := ⟨hb, A.mem_domain b⟩
  have hVW : V ≤ W := inf_le_left
  let R := A.pullback hp
  have hR : fiberTube hp.continuous V ≤ R.domain (A.indexAt b) := by
    intro x hx
    exact hx.2
  have htriv : (R.restrict (fiberTube hp.continuous V)).IsTrivial :=
    ⟨R.localFrame hR, R.localFrame_ne_zero hR⟩
  exact ⟨V, hbV, hVW, a.bijective_tensorLeft_on R (fiberTube hp.continuous V) htriv (ha V)⟩

include ha in
theorem Hom.bijective_mapSections_of_tubes :
    Bijective a.mapSections := by
  have htube := ha (⊤ : Opens B)
  change Bijective (a.mapOn (⊤ : Opens M)) at htube
  constructor
  · intro s t he
    apply L.sectionsTopEquiv.injective
    apply htube.injective
    apply Subtype.ext
    funext x
    exact congrFun (congrArg Subtype.val he) x.val
  · intro v
    obtain ⟨w, hw⟩ := htube.surjective (K.sectionsTopEquiv v)
    refine ⟨L.sectionsTopEquiv.symm w, ?_⟩
    apply K.sectionsTopEquiv.injective
    apply Subtype.ext
    funext x
    have hh := congrFun (congrArg Subtype.val hw) x
    change a.val x.val * (L.sectionsTopEquiv.symm w).val x.val = v.val x.val
    have hk := congrFun (congrArg Subtype.val (L.sectionsTopEquiv.apply_symm_apply w)) x
    change (L.sectionsTopEquiv.symm w).val x.val = w.val x at hk
    rw [hk]
    exact hh

end ComplexGeometry.LineCocycle
