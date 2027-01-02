module

public import ComplexGeometry.Sheaf.InverseImage.Along.ProjectionAlong
import ComplexGeometry.Fibration.Curve.PulledParameter
import ComplexGeometry.Sheaf.Cohomology.Compact.CompactConnecting

/-!
# Vanishing of a connecting class on a compact fiber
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

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] [T2Space X]
  (p : C(X, B)) (hp : IsProperMap p)
  {T : ShortComplex (AbSheaf (TopCat.of X))} (hT : T.ShortExact)
  {U : Opens B} (b : B) (hb : b ∈ U)

attribute [local instance] BaseMap.left BaseMap.right BaseMap.additive

set_option backward.isDefEq.respectTransparency false

include hp

theorem exists_tube_boundary
    (s : S T.X₃.obj (Opens.comap p U))
    (hs : alongConnecting (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) hT
        (top_le_tube p (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) (b := b) (fun x ↦ x.property) hb) s = 0) :
    ∃ (V : Opens B) (e : V ≤ U), b ∈ V ∧ ∃ t : S T.X₂.obj (Opens.comap p V),
      T.g.hom.app (op (Opens.comap p V)) t =
        res T.X₃.obj (show Opens.comap p V ≤ Opens.comap p U from fun _ hx ↦ e hx) s := by
  let K : Set X := p ⁻¹' {b}
  have hK : IsCompact K := hp.isCompact_preimage isCompact_singleton
  have hKU : K ⊆ (Opens.comap p U : Set X) := by
    intro x hx
    change p x ∈ U
    rw [show p x = b from hx]
    exact hb
  obtain ⟨V, hKV, e, t, ht⟩ := (alongConnecting_eq_zero_iff hT hK hKU s).mp hs
  obtain ⟨W, hW, hWU, hWV⟩ := exists_fiberTube_le p.continuous hp.isClosedMap hKV hb
  refine ⟨W, hWU, hW, res _ hWV t, ?_⟩
  have hn := ConcreteCategory.congr_hom (T.g.hom.naturality (homOfLE hWV).op) t
  change T.g.hom.app (op (Opens.comap p W)) (res _ hWV t) =
    res _ hWV (T.g.hom.app (op V) t) at hn
  rw [hn, ht, res_res]
  rfl

end DirectImage

end ComplexGeometry
