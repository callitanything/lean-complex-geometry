module

public import ComplexGeometry.Sheaf.Function.ComplexValues

/-!
# The imaginary parts of local primitives of a real cocycle
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison

namespace ComplexGeometry

variable {X : TopCat.{0}} {F : AbSheaf X}
  {G : Type} [AddCommGroup G] {ι : Type} {U : ι → Opens X}
  {L : ComplexValues F} {φ : GX X G ⟶ F} {k : G →+ ℂ}
  {z : A (GX X G) U 1} {u : A F U 0}

theorem ComplexValues.Extends.primitive_sub (h : L.Extends φ k)
    (e : d F U 0 u = cm U φ 1 z) (V : Opens X)
    (i j : ι) (hi : V ≤ U i) (hj : V ≤ U j) (x : V) :
    L.primitive u j ⟨x.val, hj x.property⟩ - L.primitive u i ⟨x.val, hi x.property⟩ =
      k ((edge (GX X G).obj U z i j hi hj).val x) := by
  have he : edge F.obj U (cm U φ 1 z) i j hi hj =
      φ.hom.app (op V) (edge (GX X G).obj U z i j hi hj) := by
    unfold edge part
    rw [cm_apply]
    exact ConcreteCategory.congr_hom (φ.hom.naturality (homOfLE _).op) _ |>.symm
  have hd := delta_zero F.obj U u i j hi hj
  change edge F.obj U (d F U 0 u) i j hi hj = _ at hd
  rw [e, he] at hd
  have hv := congrArg (fun s ↦ L.eval V s x) hd
  rw [map_sub] at hv
  change L.eval V (φ.hom.app (op V) (edge (GX X G).obj U z i j hi hj)) x =
    L.eval V (point F.obj U u j hj) x - L.eval V (point F.obj U u i hi) x at hv
  rw [L.primitive_eq, L.primitive_eq] at hv
  exact hv.symm.trans (h V (edge (GX X G).obj U z i j hi hj) x)

theorem ComplexValues.Extends.isLocallyConstant_primitive [CompactSpace X] [PreconnectedSpace X]
    (h : L.Extends φ k) (hk : ∀ g, (k g).im = 0)
    (hc : ∀ x : X, ∃ i, x ∈ U i)
    (e : d F U 0 u = cm U φ 1 z) (i : ι) :
    IsLocallyConstant (L.primitive u i) := by
  apply isLocallyConstant_of_im_eq hc
    (fun i ↦ L.continuous (U i) _) (fun i ↦ L.minimum (U i) _)
  intro i j x hi hj
  let V : Opens X := U i ⊓ U j
  let y : V := ⟨x, hi, hj⟩
  have hv := h.primitive_sub e V i j inf_le_left inf_le_right y
  have him := congrArg Complex.im hv
  rw [Complex.sub_im, hk] at him
  change (L.primitive u i ⟨x, hi⟩).im = (L.primitive u j ⟨x, hj⟩).im
  exact (sub_eq_zero.mp him).symm

end ComplexGeometry
