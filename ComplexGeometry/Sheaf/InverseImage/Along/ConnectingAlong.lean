module

public import ComplexGeometry.Sheaf.InverseImage.Along.SectionAlong

/-!
# Connecting homomorphisms for sections along a map
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology

namespace ComplexGeometry

namespace DirectImage

open CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false

variable {X Z : TopCat.{0}} (i : Z ⟶ X)
  {D V : Opens X}

attribute [local instance] BaseMap.left BaseMap.right BaseMap.additive

variable {T : ShortComplex (AbSheaf X)} (hT : T.ShortExact)

/-- Connect a local section after restricting the exact sequence along a map. -/
def alongConnecting (h : ⊤ ≤ BaseMap.pre i D) :
    S T.X₃.obj D →+ Hs ((BaseMap.inv i).obj T.X₁) 1 :=
  (connectingS (hT.map_of_exact (BaseMap.inv i)) 0).comp
    ((BaseMap.atTop _).symm.toAddMonoidHom.comp (along i T.X₃ h))

theorem alongConnecting_top (x : S T.X₃.obj ⊤) :
    alongConnecting i hT (D := ⊤) le_rfl x =
      BaseMap.extPull i T.X₁ 1 (connectingS hT 0 ((BaseMap.atTop T.X₃).symm x)) := by
  change connectingS (hT.map_of_exact (BaseMap.inv i)) 0
    ((BaseMap.atTop _).symm (along i T.X₃ le_rfl x)) = _
  rw [along_top]
  change connectingS (hT.map_of_exact (BaseMap.inv i)) 0
    ((BaseMap.atTop ((BaseMap.inv i).obj T.X₃)).symm
      (BaseMap.sec i (BaseMap.unit i T.X₃) ⊤ x)) = _
  exact (congrArg (connectingS (hT.map_of_exact (BaseMap.inv i)) 0)
    (BaseMap.extPull_sec i x).symm).trans
      (BaseMap.extPull_delta i hT ((BaseMap.atTop T.X₃).symm x)).symm

theorem alongConnecting_res (h : ⊤ ≤ BaseMap.pre i V) (e : V ≤ D) (x : S T.X₃.obj D) :
    alongConnecting i hT h (res T.X₃.obj e x) =
      alongConnecting i hT (h.trans (BaseMap.mono i e)) x := by
  change connectingS (hT.map_of_exact (BaseMap.inv i)) 0
    ((BaseMap.atTop _).symm (along i T.X₃ h (res T.X₃.obj e x))) = _
  rw [along_res]
  rfl

theorem alongConnecting_boundary (h : ⊤ ≤ BaseMap.pre i D) (x : S T.X₂.obj D) :
    alongConnecting i hT h (T.g.hom.app (op D) x) = 0 := by
  change connectingS (hT.map_of_exact (BaseMap.inv i)) 0
    ((BaseMap.atTop _).symm (along i T.X₃ h (T.g.hom.app (op D) x))) = 0
  rw [along_map]
  have hn := Sheaf.H.equiv₀_symm_naturality (isTerminalTop (α := Opens Z))
    ((BaseMap.inv i).map T.g) (along i T.X₂ h x)
  change connectingS (hT.map_of_exact (BaseMap.inv i)) 0
    ((BaseMap.atTop ((BaseMap.inv i).obj T.X₃)).symm
      (((BaseMap.inv i).map T.g).hom.app (op ⊤) (along i T.X₂ h x))) = 0
  rw [← hn]
  exact connectingS_zero (hT.map_of_exact (BaseMap.inv i)) _

end DirectImage

end ComplexGeometry
