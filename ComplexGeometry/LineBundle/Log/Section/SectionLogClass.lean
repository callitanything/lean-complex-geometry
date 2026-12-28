module

public import ComplexGeometry.LineBundle.Log.Section.SectionLogs
public import ANNS.ChapterII.CechBaseSingular
public import ANNS.ChapterII.CechLowDegree

/-!
# The singular class of section logarithms

The section has no zeros on an open set. Pass to the subtype to form
the class on this set and use the refinement of the transition cover
to compare representatives.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.LogAtlas.SectionLogs

open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable {c : L.LogAtlas} {s : M → ℂ} {V : Opens M} (a : c.SectionLogs s V)

/-- The open cover on the domain of the section logarithms. -/
abbrev cover (i : V) : Opens V :=
  Opens.comap ⟨Subtype.val, continuous_subtypeVal⟩ (a.U i)

theorem iSup_cover : iSup a.cover = ⊤ := by
  apply top_unique
  intro x hx
  exact Opens.mem_iSup.mpr ⟨x, a.mem x⟩

/-- Refinement of the pullback of the cover of the line bundle. -/
def refinement :
    Refinement (BaseMap.family (TopCat.ofHom
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M))) c.U) a.cover :=
  ⟨Subtype.val, by
    intro i x hx
    exact (a.le i hx).2
  ⟩

/-- The ordered integral Čech cocycle given by the logarithmic differences. -/
def cochain : A (GX (TopCat.of V) ℤ) a.cover 1 :=
  fun t ↦ ⟨fun x ↦ a.jump (t 0) (t 1) x.val.val, by
    apply (IsLocallyConstant.iff_continuous _).mpr
    apply (a.continuousOn_jump (t 0) (t 1)).comp_continuous
      (continuous_subtypeVal.comp continuous_subtypeVal)
    intro x
    exact ⟨x.property 0, x.property 1⟩
  ⟩

theorem cochain_apply (t : Fin 2 → V) (x : meet (X := TopCat.of V) a.cover t) :
    (a.cochain t).val x = a.jump (t 0) (t 1) x.val.val := by
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem closed : d (GX (TopCat.of V) ℤ) a.cover 1 a.cochain = 0 := by
  funext t
  apply Subtype.ext
  funext x
  obtain ⟨i,j,k,rfl⟩ : ∃ i j k, t = ![i,j,k] :=
    ⟨t 0, t 1, t 2, by funext l; fin_cases l <;> rfl⟩
  let W := meet (X := TopCat.of V) a.cover ![i,j,k]
  have hi : W ≤ a.cover i := fun _ hx ↦ hx 0
  have hj : W ≤ a.cover j := fun _ hx ↦ hx 1
  have hk : W ≤ a.cover k := fun _ hx ↦ hx 2
  have hd := congrArg (fun q : (locallyConstant (TopCat.of V) ℤ).group W ↦ q.val x)
    (delta_one _ _ a.cochain i j k hi hj hk)
  change (d (GX (TopCat.of V) ℤ) a.cover 1 a.cochain ![i,j,k]).val x = _ at hd
  rw [hd]
  simp only [Pi.zero_apply]
  have hz : ((0 : (locallyConstant (TopCat.of V) ℤ).group W).val x) = 0 := rfl
  rw [hz]
  change a.jump j k x.val.val - a.jump i k x.val.val + a.jump i j x.val.val = _
  have h := a.jump_add (hi x.property) (hj x.property) (hk x.property)
  linear_combination h

/-- The corresponding integral singular cohomology class. -/
def singularClass : SingularCohomology V ℤ 1 :=
  SingularEdge.toSingular (X := TopCat.of V) (U := a.cover) a.iSup_cover ℤ 1
    (cl a.cochain a.closed)

end ComplexGeometry.LineCocycle.LogAtlas.SectionLogs
