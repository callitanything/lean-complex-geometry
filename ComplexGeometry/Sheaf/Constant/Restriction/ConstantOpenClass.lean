module

public import ComplexGeometry.Sheaf.InverseImage.Along.ClassAlong
import ComplexGeometry.Sheaf.Constant.Restriction.ConstantOpen
import ComplexGeometry.Sheaf.Open.Restriction.OpenConnecting
public import ComplexGeometry.Sheaf.Derived.Presentation.FirstSyzygy
public import ANNS.ChapterII.CechBaseConstant

/-!
# A local model for the first cohomology of a constant sheaf
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology

namespace ComplexGeometry

namespace DirectImage

set_option backward.isDefEq.respectTransparency false

open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison

variable {X : TopCat.{0}} {P : Type} [AddCommGroup P]
  (J : InjectiveResolution (GX X P))
  (D : Opens X)

abbrev openClass : S (firstCycles J).obj D →+ Hs (GX (TopCat.of D) P) 1 :=
  classAlong (Trace.incl (D : Set X)) (firstSyzygyRow_shortExact J)
    (BaseMap.constant (Trace.incl (D : Set X)) P) (D := D)
    (Trace.top_le_tr (Set.Subset.refl (D : Set X)))

theorem openClass_eq_zero_iff (s : S (firstCycles J).obj D) :
    openClass J D s = 0 ↔
      ∃ t : S (J.cocomplex.X 0).obj D, (toFirstCycles J).hom.app (op D) t = s := by
  let : IsIso (BaseMap.adjoint (Trace.incl (D : Set X))
    (BaseMap.constant (Trace.incl (D : Set X)) P)) := isIso_adjoint_constant_open D P
  let e := asIso (BaseMap.adjoint (Trace.incl (D : Set X))
    (BaseMap.constant (Trace.incl (D : Set X)) P))
  have hleft (x : Hs ((BaseMap.inv (Trace.incl (D : Set X))).obj (GX X P)) 1) :
      Sheaf.H.map e.inv 1 (Sheaf.H.map e.hom 1 x) = x := by
    rw [← Sheaf.H.map_comp_apply, e.hom_inv_id, Sheaf.H.map_id_apply]
  have hinj : Function.Injective (Sheaf.H.map e.hom 1) := by
    intro x y hxy
    exact (hleft x).symm.trans ((congrArg (Sheaf.H.map e.inv 1) hxy).trans (hleft y))
  change Sheaf.H.map e.hom 1 (openConnecting (firstSyzygyRow_shortExact J) D s) = 0 ↔ _
  change Sheaf.H.map e.hom 1 (openConnecting (firstSyzygyRow_shortExact J) D s) = 0 ↔
    ∃ t : S (firstSyzygyRow J).X₂.obj D, (firstSyzygyRow J).g.hom.app (op D) t = s
  rw [← openConnecting_eq_zero_iff (firstSyzygyRow_shortExact J) D s]
  exact ⟨fun h ↦ hinj (h.trans (map_zero _).symm), fun h ↦ h ▸ map_zero _⟩

theorem surjective_openClass [T2Space ↥D] [ParacompactSpace ↥D] :
    Function.Surjective (openClass J D) := by
  let : IsIso (BaseMap.adjoint (Trace.incl (D : Set X))
    (BaseMap.constant (Trace.incl (D : Set X)) P)) := isIso_adjoint_constant_open D P
  let e := asIso (BaseMap.adjoint (Trace.incl (D : Set X))
    (BaseMap.constant (Trace.incl (D : Set X)) P))
  let : Injective (firstSyzygyRow J).X₂ := by
    change Injective (J.cocomplex.X 0)
    exact J.injective 0
  intro y
  obtain ⟨s, hs⟩ := surjective_openConnecting (firstSyzygyRow_shortExact J) D
    (Sheaf.H.map e.inv 1 y)
  refine ⟨s, ?_⟩
  change Sheaf.H.map e.hom 1 (openConnecting (firstSyzygyRow_shortExact J) D s) = y
  rw [hs, ← Sheaf.H.map_comp_apply, e.inv_hom_id, Sheaf.H.map_id_apply]

end DirectImage

end ComplexGeometry
