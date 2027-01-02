module

public import ComplexGeometry.LineBundle.Log.LogHom
public import ComplexGeometry.LineBundle.Log.LogClass

/-!
# Additive class of the transition logarithms of a Hom line
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology ANNS.LineClass

namespace ComplexGeometry

namespace LineCocycle.LogAtlas

set_option backward.isDefEq.respectTransparency false

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  (u : L.LogAtlas) (v : K.LogAtlas)

theorem holomorphicClass_hom :
    (u.hom v).holomorphicClass = v.holomorphicClass - u.holomorphicClass := by
  let ru : Refinement (X := TopCat.of M) u.U (u.hom v).U := by
    refine ⟨id, ?_⟩
    intro i
    change u.U i ⊓ v.U i ≤ u.U i
    exact inf_le_left
  let rv : Refinement (X := TopCat.of M) v.U (u.hom v).U := by
    refine ⟨id, ?_⟩
    intro i
    change u.U i ⊓ v.U i ≤ v.U i
    exact inf_le_right
  let F := holomorphicAdditiveSheaf E M
  let pu : A F (u.hom v).U 1 := pull F.obj ru 1 u.cochain
  let pv : A F (u.hom v).U 1 := pull F.obj rv 1 v.cochain
  have hu : d F (u.hom v).U 1 pu = 0 := by
    dsimp only [pu]
    rw [d_pull, u.closed, map_zero]
  have hv : d F (u.hom v).U 1 pv = 0 := by
    dsimp only [pv]
    rw [d_pull, v.closed, map_zero]
  have he : (u.hom v).cochain = pv - pu := by
    funext t
    change (_ : HolomorphicFunction E (meet (X := TopCat.of M) (u.hom v).U t : Opens M)) = _
    ext x
    rfl
  have hcl : cl (u.hom v).cochain (u.hom v).closed = cl pv hv - cl pu hu := by
    rw [← cl_sub pv pu hv hu]
    exact cl_eq_mk _ _ _ _ he
  have hru := kappa_refine ru u.iSup_eq_top (u.hom v).iSup_eq_top (cl u.cochain u.closed)
  have hrv := kappa_refine rv v.iSup_eq_top (u.hom v).iSup_eq_top (cl v.cochain v.closed)
  rw [cl_pull] at hru hrv
  change kappa F 1 (u.hom v).iSup_eq_top (cl pu hu) = u.holomorphicClass at hru
  change kappa F 1 (u.hom v).iSup_eq_top (cl pv hv) = v.holomorphicClass at hrv
  change kappa F 1 (u.hom v).iSup_eq_top (cl (u.hom v).cochain (u.hom v).closed) = _
  rw [hcl, map_sub, hrv, hru]

end LineCocycle.LogAtlas

end ComplexGeometry
