module

import ComplexGeometry.Sheaf.Cohomology.Compact.CompactConstant
import ComplexGeometry.Sheaf.Cohomology.FlasqueComparison
import ComplexGeometry.Sheaf.Derived.Presentation.FirstComparison
public import ComplexGeometry.Sheaf.InverseImage.Along.ConnectingAlong
public import Mathlib.Topology.Sheaves.Flasque
import ComplexGeometry.Sheaf.Cohomology.Connecting.ConnectingComparison

/-!
# Connecting classes on compact sets from a flasque presentation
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

variable {X : TopCat.{0}} {Z : Set X}
  [Trace.PointSeparated Z] (hZ : IsCompact Z)
  {T : ShortComplex (AbSheaf X)} (hT : T.ShortExact)

attribute [local instance] BaseMap.left BaseMap.right BaseMap.additive
attribute [local instance] has_ext enough

set_option backward.isDefEq.respectTransparency false in
include hZ in
theorem exists_alongConnecting_of_flasque (hf : TopCat.Sheaf.IsFlasque T.X₂)
    (y : Hs ((BaseMap.inv (Trace.incl Z)).obj T.X₁) 1) :
    ∃ (V : Opens X) (h : Z ⊆ (V : Set X)) (s : S T.X₃.obj V),
      alongConnecting (Trace.incl Z) hT (D := V) (Trace.top_le_tr h) s = y := by
  let J := injectiveResolution T.X₁
  let R := firstSyzygyRow J
  have hR : R.ShortExact := firstSyzygyRow_shortExact J
  let u : T ⟶ R := firstComparison hT J (𝟙 T.X₁)
  have hu : u.τ₁ = 𝟙 T.X₁ := firstComparison_τ₁ hT J (𝟙 T.X₁)
  let : IsIso u.τ₁ := by rw [hu]; infer_instance
  let : Injective R.X₂ := by
    change Injective (J.cocomplex.X 0)
    exact J.injective 0
  obtain ⟨V, hV, s, hs⟩ := exists_alongConnecting hZ hR y
  obtain ⟨t, z, hz⟩ := comparison_lift hT hR u V hf s
  refine ⟨V, hV, t, ?_⟩
  have hzero := alongConnecting_boundary (Trace.incl Z) hR (Trace.top_le_tr hV) z
  rw [hz, map_sub, sub_eq_zero] at hzero
  have hn := alongConnecting_natural hT hR u (Trace.incl Z) (Trace.top_le_tr hV) t
  have hi : (BaseMap.inv (Trace.incl Z)).map u.τ₁ =
      𝟙 ((BaseMap.inv (Trace.incl Z)).obj T.X₁) := by
    change (BaseMap.inv (Trace.incl Z)).map (show T.X₁ ⟶ T.X₁ from u.τ₁) = _
    rw [hu]
    exact (BaseMap.inv (Trace.incl Z)).map_id T.X₁
  rw [hi] at hn
  change alongConnecting (Trace.incl Z) hR (Trace.top_le_tr hV)
      (u.τ₃.hom.app (op V) t) =
    Sheaf.H.map (𝟙 ((BaseMap.inv (Trace.incl Z)).obj T.X₁)) 1
      (alongConnecting (Trace.incl Z) hT (Trace.top_le_tr hV) t) at hn
  rw [Sheaf.H.map_id_apply] at hn
  exact hn.symm.trans (hzero.symm.trans hs)

end DirectImage

end ComplexGeometry
