module

public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology

/-!
# Holomorphic transition functions of local primitives
-/

@[expose] public noncomputable section

open ComplexGeometry
open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology ANNS.LineClass

namespace ComplexGeometry.SurfaceAnalysis.Primitive

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option Elab.async false

structure Transitions (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] where
  U : M → Opens M
  mem : ∀ i, i ∈ U i
  log : M → M → M → ℂ
  regular : ∀ i j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (log i j) (↑(U i) ∩ ↑(U j))
  add : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → log i j x + log j k x = log i k x

namespace Transitions
variable (c : Transitions E M)

theorem iSup_eq_top : iSup c.U = ⊤ := by
  apply top_unique
  intro x hx
  exact Opens.mem_iSup.mpr ⟨x, c.mem x⟩

def cochain : A (holomorphicAdditiveSheaf E M) c.U 1 :=
  fun t ↦ (⟨fun x ↦ c.log (t 0) (t 1) x.val, by
    exact (c.regular _ _).comp_contMDiff contMDiff_subtypeVal
      (fun x ↦ ⟨x.property 0, x.property 1⟩)
  ⟩ : HolomorphicFunction E (meet (X := TopCat.of M) c.U t : Opens M))

theorem cochain_apply (t : Fin 2 → M) (x : meet (X := TopCat.of M) c.U t) :
    (show HolomorphicFunction E (meet (X := TopCat.of M) c.U t : Opens M) from
      c.cochain t) x = c.log (t 0) (t 1) x.val := by
  rfl

theorem closed : d (holomorphicAdditiveSheaf E M) c.U 1 c.cochain = 0 := by
  funext t
  obtain ⟨i,j,k,rfl⟩ : ∃ i j k, t = ![i,j,k] :=
    ⟨t 0, t 1, t 2, by funext l; fin_cases l <;> rfl⟩
  let W := meet (X := TopCat.of M) c.U ![i,j,k]
  have hi : W ≤ c.U i := fun _ hx ↦ hx 0
  have hj : W ≤ c.U j := fun _ hx ↦ hx 1
  have hk : W ≤ c.U k := fun _ hx ↦ hx 2
  change (_ : HolomorphicFunction E W) = 0
  ext x
  have h := congrArg (fun q : (holomorphicAdditiveSheaf E M).obj.obj (op W) ↦
    (show HolomorphicFunction E W from q) x)
    (ANNS.ChapterII.OrderedCech.delta_one _ _ c.cochain i j k hi hj hk)
  change (show HolomorphicFunction E W from d (holomorphicAdditiveSheaf E M) c.U 1 c.cochain ![i,j,k]) x = _ at h
  rw [h]
  change c.log j k x - c.log i k x + c.log i j x = 0
  have ha := c.add i j k x (hi x.property) (hj x.property) (hk x.property)
  linear_combination ha

theorem split [Subsingleton (holomorphicCohomology E M 1)] :
    ∃ g : M → M → ℂ, (∀ i, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (g i) ↑(c.U i)) ∧
      ∀ i j x, x ∈ c.U i → x ∈ c.U j → g j x - g i x = c.log i j x := by
  classical
  have hcl : cl c.cochain c.closed = 0 := by
    apply degree_one_inj (holomorphicAdditiveSheaf E M) c.iSup_eq_top
    rw [map_zero]
    exact Subsingleton.elim (α:=holomorphicCohomology E M 1) _ _
  obtain ⟨v, hv⟩ := (cl_zero_iff c.cochain c.closed).mp hcl
  let W (i : M) := meet (X := TopCat.of M) c.U (fun _ : Fin 1 ↦ i)
  have hW (i : M) : W i = c.U i := by
    ext x
    change (∀ l : Fin 1, x ∈ c.U ((fun _ : Fin 1 ↦ i) l)) ↔ x ∈ c.U i
    simp
  let g : M → M → ℂ := fun i x ↦
    if hx : x ∈ W i then (show HolomorphicFunction E (W i) from v (fun _ : Fin 1 ↦ i)) ⟨x, hx⟩ else 0
  have hg (i : M) (x : W i) : g i x.val =
      (show HolomorphicFunction E (W i) from v (fun _ : Fin 1 ↦ i)) x := by
    simp [g, x.property]
  refine ⟨g, ?_, ?_⟩
  · intro i x hx
    have hxW : x ∈ W i := hW i ▸ hx
    have he : (fun x : W i ↦ g i x.val) = (show HolomorphicFunction E (W i) from v (fun _ : Fin 1 ↦ i)) := by
      funext y
      exact hg i y
    have hh : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (g i) x := by
      apply (contMDiffAt_subtype_iff (x := (⟨x, hxW⟩ : W i))).mp
      rw [he]
      exact (show HolomorphicFunction E (W i) from v (fun _ : Fin 1 ↦ i)).contMDiff.contMDiffAt
    exact hh.contMDiffWithinAt
  · intro i j x hi hj
    let O := meet (X := TopCat.of M) c.U ![i,j]
    have hi' : O ≤ c.U i := fun _ hz ↦ hz 0
    have hj' : O ≤ c.U j := fun _ hz ↦ hz 1
    let y : O := ⟨x, by intro l; fin_cases l <;> assumption⟩
    have hh := congrArg (fun q : (holomorphicAdditiveSheaf E M).obj.obj (op O) ↦
      (show HolomorphicFunction E O from q) y) (delta_zero _ _ v i j hi' hj')
    rw [hv] at hh
    dsimp only [edge, point, part, res] at hh
    change c.log i j x =
      (show HolomorphicFunction E (W j) from v (fun _ : Fin 1 ↦ j)) ⟨x, hW j ▸ hj⟩ -
      (show HolomorphicFunction E (W i) from v (fun _ : Fin 1 ↦ i)) ⟨x, hW i ▸ hi⟩ at hh
    rw [hg i ⟨x, hW i ▸ hi⟩, hg j ⟨x, hW j ▸ hj⟩]
    exact hh.symm

end Transitions
end ComplexGeometry.SurfaceAnalysis.Primitive
