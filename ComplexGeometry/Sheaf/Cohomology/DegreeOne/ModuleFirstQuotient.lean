module

public import ComplexGeometry.Sheaf.Derived.Presentation.FirstQuotient
import ComplexGeometry.Sheaf.Derived.Presentation.FirstBoundaryRows
import ComplexGeometry.Sheaf.Constant.Restriction.ConstantDirectImage
public import Oka.ModuleFlasque
public import ANNS.ChapterII.CechBaseSections
public import ComplexGeometry.Sheaf.Derived.Presentation.FirstBoundaryQuotient

/-!
# The first cohomology of the pushed module resolution as an abelian quotient
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Resolution
open ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology

namespace ComplexGeometry

namespace DirectImage

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
  {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
  {p : C(X, Y)}
  (σ : S ⟶ ((Opens.map (TopCat.ofHom p)).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
  {M : SheafOfModules.{0} R} (J : InjectiveResolution M)

attribute [local instance] push_leftExact push_additive

set_option backward.isDefEq.respectTransparency false

theorem additive_quotient_exact :
    ((quotientRow σ J).map (SheafOfModules.toSheaf S)).Exact := by
  let F := SheafOfModules.toSheaf S
  let Q := quotientRow σ J
  let h : Epi (F.map (toBoundaries σ J)) := (under_exact (firstRow_shortExact σ J)).epi_g
  have he : Epi (F.map (toBoundaries σ J) ≫ Limits.kernelComparison Q.g F) := by
    infer_instance
  apply (ShortComplex.exact_iff_epi_kernel_lift (Q.map F)).2
  change Epi (Limits.kernel.lift (F.map Q.g) (F.map Q.f) (Q.map F).zero)
  have hh : Limits.kernel.lift (F.map Q.g) (F.map Q.f) (Q.map F).zero =
      F.map (toBoundaries σ J) ≫ Limits.kernelComparison Q.g F := by
    apply (cancel_mono (Limits.kernel.ι (F.map Q.g))).1
    simp only [Category.assoc, Limits.kernelComparison_comp_ι, ← Functor.map_comp,
      toBoundaries, Limits.kernel.lift_ι]
    dsimp [Q, quotientRow]
    rw [Limits.kernel.lift_ι]
  rw [hh]
  exact he

theorem additive_quotient_epi :
    Epi ((SheafOfModules.toSheaf S).map (Cech.π σ J 1)) := by
  exact (under_exact (secondRow_shortExact σ J)).epi_g

abbrev additiveRow :=
  (Resolution.row J 0).map (SheafOfModules.toSheaf R)

def moduleFirstQuotient :
    FirstQuotient (BaseMap.push (TopCat.ofHom p)) (additiveRow J) where
  obj := under (Cech.H σ J 1)
  π := (SheafOfModules.toSheaf S).map (Cech.π σ J 1)
  zero := by
    exact ((quotientRow σ J).map (SheafOfModules.toSheaf S)).zero
  epi := additive_quotient_epi σ J
  exact := by
    exact additive_quotient_exact σ J

end DirectImage

end ComplexGeometry
