module

public import ComplexGeometry.LineBundle.Log.Basic
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ANNS.ChapterII.CechLowDegree

/-!
# The sheaf class of a holomorphic system of transition logarithms

The ordered Čech cocycle defines a class on the manifold. Its
pullback is represented by the same functions composed with the map
on the inverse image of the original cover.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.LogAtlas

open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable (c : L.LogAtlas)

/-- The ordered cochain of normalized transition logarithms. -/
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

/-- The class in the cohomology of holomorphic functions
associated with this choice of logarithms. -/
def holomorphicClass : holomorphicCohomology E M 1 :=
  kappa (holomorphicAdditiveSheaf E M) 1 c.iSup_eq_top (cl c.cochain c.closed)

variable {F : Type*} {N : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace N] [ChartedSpace F N] {f : N → M}

theorem holomorphicClass_pullback (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ f) :
    holomorphicCohomologyPullback hf 1 c.holomorphicClass =
      kappa (holomorphicAdditiveSheaf F N) 1
        (BaseMap.cover (TopCat.ofHom ⟨f, hf.continuous⟩) c.iSup_eq_top)
        (BaseMap.onCoh _ (holomorphicAdditiveMap hf) c.U 1 (cl c.cochain c.closed)) := by
  exact BaseMap.pullSheaf_kappa _ _ _ _

end ComplexGeometry.LineCocycle.LogAtlas
