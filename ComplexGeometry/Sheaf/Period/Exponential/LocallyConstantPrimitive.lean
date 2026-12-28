module

public import ComplexGeometry.Sheaf.Function.ComplexValues

/-!
# A primitive of a Čech cocycle with locally constant coefficients
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison

namespace ComplexGeometry

variable {X : TopCat.{0}}
  {G : Type} [AddCommGroup G] {ι : Type} {U : ι → Opens X}

theorem exists_primitive_of_locallyConstant {z : A (GX X G) U 1}
    (g : ∀ i, U i → G) (hg : ∀ i, IsLocallyConstant (g i))
    (e : ∀ (V : Opens X) (i j : ι) (hi : V ≤ U i) (hj : V ≤ U j) (x : V),
      g j ⟨x.val, hj x.property⟩ - g i ⟨x.val, hi x.property⟩ =
        (edge (GX X G).obj U z i j hi hj).val x) :
    ∃ v : A (GX X G) U 0, d (GX X G) U 0 v = z := by
  let v : A (GX X G) U 0 := fun t ↦
    ⟨fun x ↦ g (t 0) ⟨x.val, x.property 0⟩,
      (hg (t 0)).comp_continuous (continuous_subtypeVal.subtype_mk _)⟩
  refine ⟨v, ?_⟩
  funext t
  obtain ⟨i, j, rfl⟩ : ∃ i j, t = ![i,j] :=
    ⟨t 0, t 1, by funext l; fin_cases l <;> rfl⟩
  let W := meet U ![i,j]
  have hi : W ≤ U i := fun _ hx ↦ hx 0
  have hj : W ≤ U j := fun _ hx ↦ hx 1
  apply Subtype.ext
  funext x
  have hd := congrArg (fun q : (GX X G).obj.obj (op W) ↦ q.val x)
    (delta_zero _ _ v i j hi hj)
  change ((d (GX X G) U 0 v ![i,j]).val x) = _ at hd
  rw [hd]
  exact e W i j hi hj x

end ComplexGeometry
