module

public import ComplexGeometry.Sheaf.Cohomology.Compact.CompactConnecting
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantInclusion
public import ComplexGeometry.Sheaf.Constant.Restriction.ConstantAlong
public import ANNS.ChapterII.CompactTraceAcyclic

/-!
# First cohomology of locally constant functions on a compact subset
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

namespace DirectImage

open CategoryTheory.Limits CategoryTheory.Abelian
set_option backward.isDefEq.respectTransparency false
attribute [local instance] BaseMap.left BaseMap.right BaseMap.additive
attribute [local instance] has_ext enough

variable {X : TopCat.{0}} {Z : Set X} {D : Opens X}
  [Trace.PointSeparated Z] (hZ : IsCompact Z)

include hZ

theorem exists_alongConnecting {T : ShortComplex (AbSheaf X)}
    (hT : T.ShortExact) [CategoryTheory.Injective T.X₂]
    (y : Hs ((BaseMap.inv (Trace.incl Z)).obj T.X₁) 1) :
    ∃ (V : Opens X) (h : Z ⊆ (V : Set X)) (s : S T.X₃.obj V),
      alongConnecting (Trace.incl Z) hT (D := V) (Trace.top_le_tr h) s = y := by
  let : PreservesFiniteLimits (BaseMap.inv (Trace.incl Z)) := BaseMap.left _
  let : PreservesFiniteColimits (BaseMap.inv (Trace.incl Z)) := BaseMap.right _
  let : (BaseMap.inv (Trace.incl Z)).Additive := BaseMap.additive _
  let : (BaseMap.inv (Trace.incl Z)).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  let h := hT.map_of_exact (BaseMap.inv (Trace.incl Z))
  have hz := Along.acyclic hZ T.X₂ 0
  obtain ⟨a, ha⟩ := Sheaf.H.longSequence_exact₁ h y (hz.elim _ _) rfl
  obtain ⟨V, hV, s, hs⟩ := Trace.sections_onto hZ T.X₃ (BaseMap.atTop _ a)
  refine ⟨V, hV, s, ?_⟩
  change connectingS h 0 ((BaseMap.atTop _).symm
    (along (Trace.incl Z) T.X₃ (Trace.top_le_tr hV) s)) = y
  rw [along_inclusion T.X₃ hV, hs]
  have he := (BaseMap.atTop (T.map (BaseMap.inv (Trace.incl Z))).X₃).symm_apply_apply a
  exact (congrArg (connectingS h 0) he).trans ha

variable {P : Type} [AddCommGroup P] (J : InjectiveResolution (GX X P))

theorem constantAlong_eq_zero_iff (h : Z ⊆ (D : Set X)) (s : S (firstCycles J).obj D) :
    constantAlong J (Trace.incl Z) (D := D) (Trace.top_le_tr h) s = 0 ↔
      ∃ V : Opens X, Z ⊆ (V : Set X) ∧
        ∃ (e : V ≤ D) (t : S (J.cocomplex.X 0).obj V),
          (toFirstCycles J).hom.app (op V) t = res _ e s := by
  let : IsIso (BaseMap.adjoint (Trace.incl Z) (BaseMap.constant (Trace.incl Z) P)) :=
    isIso_adjoint_constant_inclusion Z P
  let q := asIso (BaseMap.adjoint (Trace.incl Z) (BaseMap.constant (Trace.incl Z) P))
  have hleft (x : Hs ((BaseMap.inv (Trace.incl Z)).obj (GX X P)) 1) :
      Sheaf.H.map q.inv 1 (Sheaf.H.map q.hom 1 x) = x := by
    rw [← Sheaf.H.map_comp_apply, q.hom_inv_id, Sheaf.H.map_id_apply]
  have hinj : Function.Injective (Sheaf.H.map q.hom 1) := by
    intro x y hxy
    exact (hleft x).symm.trans ((congrArg (Sheaf.H.map q.inv 1) hxy).trans (hleft y))
  change Sheaf.H.map q.hom 1 (alongConnecting (Trace.incl Z) (firstSyzygyRow_shortExact J)
    (Trace.top_le_tr h) s) = 0 ↔ _
  change Sheaf.H.map q.hom 1 (alongConnecting (Trace.incl Z) (firstSyzygyRow_shortExact J)
    (Trace.top_le_tr h) s) = 0 ↔
    ∃ V : Opens X, Z ⊆ (V : Set X) ∧ ∃ (e : V ≤ D) (t : S (firstSyzygyRow J).X₂.obj V),
      (firstSyzygyRow J).g.hom.app (op V) t = res (firstSyzygyRow J).X₃.obj e s
  rw [← alongConnecting_eq_zero_iff (firstSyzygyRow_shortExact J) hZ h s]
  exact ⟨fun hh ↦ hinj (hh.trans (map_zero _).symm), fun hh ↦ hh ▸ map_zero _⟩

theorem exists_constantAlong (y : Hs (GX (TopCat.of Z) P) 1) :
    ∃ (V : Opens X) (h : Z ⊆ (V : Set X)) (s : S (firstCycles J).obj V),
      constantAlong J (Trace.incl Z) (D := V) (Trace.top_le_tr h) s = y := by
  let : IsIso (BaseMap.adjoint (Trace.incl Z) (BaseMap.constant (Trace.incl Z) P)) :=
    isIso_adjoint_constant_inclusion Z P
  let q := asIso (BaseMap.adjoint (Trace.incl Z) (BaseMap.constant (Trace.incl Z) P))
  let : Injective (firstSyzygyRow J).X₂ := by
    change Injective (J.cocomplex.X 0)
    exact J.injective 0
  obtain ⟨V, hV, s, hs⟩ := exists_alongConnecting hZ (firstSyzygyRow_shortExact J)
    (Sheaf.H.map q.inv 1 y)
  refine ⟨V, hV, s, ?_⟩
  change Sheaf.H.map q.hom 1 (alongConnecting (Trace.incl Z) (firstSyzygyRow_shortExact J)
    (Trace.top_le_tr hV) s) = y
  rw [hs, ← Sheaf.H.map_comp_apply, q.inv_hom_id, Sheaf.H.map_id_apply]

end DirectImage

end ComplexGeometry
