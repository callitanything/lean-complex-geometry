module

public import ComplexGeometry.LineBundle.Log.Section.SectionLogClass
public import ComplexGeometry.LineBundle.Log.LogClass
public import ComplexGeometry.Sheaf.Comparison.Real.SingularHolomorphic

/-!
# Restriction of a holomorphic logarithm class to the nonzero locus

The two Čech representatives differ by the coboundary of the local
section logarithms. The comparison commutes with refinement and
pullback to the open subset.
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

/-- The logarithms of the local coefficients, viewed as a zero-cochain. -/
def primitives : A (holomorphicAdditiveSheaf E V) a.cover 0 :=
  fun t ↦ (⟨fun x ↦ a.log (t 0) x.val.val, by
    exact (a.regular (t 0)).comp_contMDiff
      (contMDiff_subtypeVal.comp contMDiff_subtypeVal) (fun x ↦ x.property 0)
  ⟩ : HolomorphicFunction E (meet (X := TopCat.of V) a.cover t : Opens V))

/-- Restrict the original transition logarithms and refine them to the
cover on which the given section has logarithms. -/
def transitions : A (holomorphicAdditiveSheaf E V) a.cover 1 :=
  pull (holomorphicAdditiveSheaf E V).obj a.refinement 1
    (BaseMap.onC _ (holomorphicAdditiveMap (contMDiff_subtypeVal (U := V))) c.U 1 c.cochain)

theorem coboundary_primitives :
    d (holomorphicAdditiveSheaf E V) a.cover 0 a.primitives =
      cm a.cover (constantToHolomorphic E V (Int.castRingHom ℂ).toAddMonoidHom) 1 a.cochain -
        a.transitions := by
  funext t
  obtain ⟨i,j,rfl⟩ : ∃ i j, t = ![i,j] :=
    ⟨t 0, t 1, by funext l; fin_cases l <;> rfl⟩
  let W := meet (X := TopCat.of V) a.cover ![i,j]
  have hi : W ≤ a.cover i := fun _ hx ↦ hx 0
  have hj : W ≤ a.cover j := fun _ hx ↦ hx 1
  change (_ : HolomorphicFunction E W) = _
  ext x
  have hd := congrArg (fun q : (holomorphicAdditiveSheaf E V).obj.obj (op W) ↦
    (show HolomorphicFunction E W from q) x)
    (delta_zero _ _ a.primitives i j hi hj)
  change (show HolomorphicFunction E W from d (holomorphicAdditiveSheaf E V) a.cover 0
    a.primitives ![i,j]) x = _ at hd
  rw [hd]
  change a.log j x.val.val - a.log i x.val.val =
    (a.jump i j x.val.val : ℂ) - c.log i.val j.val x.val.val
  have hjump := a.cast_jump (hi x.property) (hj x.property)
  change (a.jump i j x.val.val : ℂ) = c.log i.val j.val x.val.val -
    a.log i x.val.val + a.log j x.val.val at hjump
  linear_combination -hjump

theorem comparison_cover :
    hm a.cover (constantToHolomorphic E V (Int.castRingHom ℂ).toAddMonoidHom) 1
        (cl a.cochain a.closed) =
      onH (holomorphicAdditiveSheaf E V).obj a.refinement 1
        (BaseMap.onCoh _ (holomorphicAdditiveMap (contMDiff_subtypeVal (U := V))) c.U 1
          (cl c.cochain c.closed)) := by
  rw [cl_cm, BaseMap.cl_onC, cl_pull]
  have h₁ : d (holomorphicAdditiveSheaf E V) a.cover 1
      (cm a.cover (constantToHolomorphic E V (Int.castRingHom ℂ).toAddMonoidHom) 1 a.cochain) = 0 := by
    rw [d_cm, a.closed, map_zero]
  have h₂ : d (holomorphicAdditiveSheaf E V) a.cover 1 a.transitions = 0 := by
    dsimp only [transitions]
    rw [d_pull, BaseMap.d_onC, c.closed, map_zero, map_zero]
  have hz : cl (cm a.cover (constantToHolomorphic E V (Int.castRingHom ℂ).toAddMonoidHom)
      1 a.cochain - a.transitions) (by rw [map_sub, h₁, h₂, sub_self]) = 0 :=
    (cl_zero_iff _ _).mpr ⟨a.primitives, a.coboundary_primitives⟩
  have hs := cl_sub _ _ h₁ h₂
  exact sub_eq_zero.mp (hs.symm.trans hz)

theorem singularToHolomorphic_singularClass [T2Space V] [ParacompactSpace V] :
    singularToHolomorphic E V (Int.castRingHom ℂ).toAddMonoidHom 1 a.singularClass =
      holomorphicCohomologyPullback (contMDiff_subtypeVal (U := V)) 1 c.holomorphicClass := by
  rw [singularClass, singularToHolomorphic_cover, ← kappa_natural, a.comparison_cover,
    kappa_refine a.refinement
      (BaseMap.cover (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M))) c.iSup_eq_top)
      a.iSup_cover, ← c.holomorphicClass_pullback]

end ComplexGeometry.LineCocycle.LogAtlas.SectionLogs
