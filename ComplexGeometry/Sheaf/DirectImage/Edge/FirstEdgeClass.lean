module

public import Oka.PointCohomology
public import Oka.CechDirectImage

/-!
# The degree-one edge map in terms of a resolution
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Oka.Grauert.Serre Resolution
open scoped Topology

namespace ComplexGeometry

namespace DirectImage

set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
  {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
  {f : TopCat.of X ⟶ TopCat.of Y}
  (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
  {M : SheafOfModules.{0} R} (J : InjectiveResolution M)

/-- Global classes in degree one represented by sections of the first syzygy. -/
abbrev connecting : Sec (syz J 1) ⊤ →+ (under M).H 1 :=
  (δ J 0 0).comp (hzero (syz J 1)).toAddMonoidHom

theorem connecting_surjective : Function.Surjective (connecting J) := by
  exact (delta_onto J 0 0).comp (hzero (syz J 1)).surjective

theorem connecting_smul (s : Coeff R ⊤) (x : Sec (syz J 1) ⊤) :
    connecting J (s • x) = Sheaf.H.map (mult M s) 1 (connecting J x) := by
  change δ J 0 0 (hzero (syz J 1) (s • x)) = _
  rw [hzero_smul]
  exact delta_smul s (row_exact J 0) 0 (hzero (syz J 1) x)

theorem connecting_ker_le :
    (connecting J).ker ≤ (pointClass σ J 1).ker := by
  intro x hx
  have hx' : δ J 0 0 (hzero (syz J 1) x) = 0 := hx
  have hb : Cech.Boundary J 1 x := (delta_zero J 0 x).mp hx'
  let y := (topSec σ (syz J 1)).symm x
  change action (Cech.π σ J 1) ⊤ y = 0
  apply Cech.global_boundary σ y
  change Cech.Boundary J 1 ((topSec σ (syz J 1)) ((topSec σ (syz J 1)).symm x))
  rw [AddEquiv.apply_symm_apply]
  exact hb

/-- The degree-one edge map in the homology of the pushed resolution. -/
def edgeClass : (under M).H 1 →+ Sec (Cech.H σ J 1) ⊤ :=
  (connecting J).liftOfSurjective (connecting_surjective J)
    ⟨pointClass σ J 1, connecting_ker_le σ J⟩

theorem edgeClass_connecting (x : Sec (syz J 1) ⊤) :
    edgeClass σ J (connecting J x) = pointClass σ J 1 x := by
  have he := ((connecting J).liftOfSurjective (connecting_surjective J)).symm_apply_apply
    ⟨pointClass σ J 1, connecting_ker_le σ J⟩
  exact congrArg (fun q : {g : Sec (syz J 1) ⊤ →+ Sec (Cech.H σ J 1) ⊤ //
    (connecting J).ker ≤ g.ker} ↦ q.val x) he

theorem edgeClass_smul (s : Coeff S ⊤) (x : (under M).H 1) :
    edgeClass σ J (Sheaf.H.map (mult M (pull σ ⊤ s)) 1 x) =
      s • edgeClass σ J x := by
  obtain ⟨y, rfl⟩ := connecting_surjective J x
  rw [← connecting_smul, edgeClass_connecting, edgeClass_connecting]
  exact pointClass_smul σ J 1 s y

end DirectImage

end ComplexGeometry
