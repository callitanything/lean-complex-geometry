module

public import ComplexGeometry.LineBundle.Log.LogClass
public import ComplexGeometry.LineBundle.Pullback.Basic

/-!
# Pulling back transition logarithms and their class
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology ANNS.LineClass

namespace ComplexGeometry

namespace LineCocycle.LogAtlas

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  (u : L.LogAtlas)
  {F : Type*} {N : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace N] [ChartedSpace F N] {f : N → M}
  (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ f)

def pullback : (L.pullback hf).LogAtlas where
  U i := Opens.comap ⟨f, hf.continuous⟩ (u.U (f i))
  mem i := u.mem (f i)
  le i _ hx := u.le (f i) hx
  log i j := u.log (f i) (f j) ∘ f
  regular i j := (u.regular (f i) (f j)).comp hf.contMDiffOn (fun _ hx ↦ hx)
  exp i j x hi hj := u.exp (f i) (f j) (f x) hi hj
  add i j k x hi hj hk := u.add (f i) (f j) (f k) (f x) hi hj hk

theorem pullback_holomorphicClass :
    (u.pullback hf).holomorphicClass = holomorphicCohomologyPullback hf 1 u.holomorphicClass := by
  let q : TopCat.of N ⟶ TopCat.of M := TopCat.ofHom ⟨f, hf.continuous⟩
  let r : Refinement (X := TopCat.of N) (BaseMap.family q u.U) (u.pullback hf).U :=
    ⟨f, fun _ ↦ le_rfl⟩
  have he : (u.pullback hf).cochain =
      pull (holomorphicAdditiveSheaf F N).obj r 1
        (BaseMap.onC q (holomorphicAdditiveMap hf) u.U 1 u.cochain) := by
    funext t
    change (_ : HolomorphicFunction F (meet (X := TopCat.of N) (u.pullback hf).U t : Opens N)) = _
    ext x
    rfl
  rw [u.holomorphicClass_pullback hf]
  rw [← kappa_refine r (BaseMap.cover q u.iSup_eq_top) (u.pullback hf).iSup_eq_top]
  rw [BaseMap.cl_onC, cl_pull]
  change kappa (holomorphicAdditiveSheaf F N) 1 (u.pullback hf).iSup_eq_top
    (cl (u.pullback hf).cochain (u.pullback hf).closed) = _
  apply congrArg (kappa (holomorphicAdditiveSheaf F N) 1 (u.pullback hf).iSup_eq_top)
  exact cl_eq_mk _ _ _ _ he

end LineCocycle.LogAtlas

end ComplexGeometry
