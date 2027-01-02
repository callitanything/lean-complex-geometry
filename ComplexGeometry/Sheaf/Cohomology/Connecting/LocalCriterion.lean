module

public import Mathlib.Algebra.Category.Grp.EpiMono
public import ANNS.ChapterII.LerayLocalLifts
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Topology.Sheaves.LocallySurjective
public import ComplexGeometry.Sheaf.Cohomology.Connecting.LocalExact

/-!
# Local lifts into an exact complex of additive sheaves
-/

@[expose] public noncomputable section

open TopologicalSpace
open scoped Topology

namespace ComplexGeometry.DirectImage

open CategoryTheory CategoryTheory.Limits Opposite
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


variable {X : TopCat.{0}} (T : ShortComplex (AbSheaf X))

/-- A local lift of each section in the kernel suffices for exactness. -/
theorem exact_of_local_preimages
    (h : ∀ (D : Opens X) (s : S T.X₂.obj D), T.g.hom.app (op D) s = 0 →
      ∀ b ∈ D, ∃ (V : Opens X) (i : V ≤ D), b ∈ V ∧
        ∃ t : S T.X₁.obj V, T.f.hom.app (op V) t = res T.X₂.obj i s) : T.Exact := by
  let k := kernel.ι T.g
  let q := kernel.lift T.g T.f T.zero
  apply (ShortComplex.exact_iff_epi_kernel_lift T).mpr
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi q).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff q.hom).mpr
  intro D r b hb
  have hr : T.g.hom.app (op D) (k.hom.app (op D) r) = 0 :=
    congrArg (fun f : kernel T.g ⟶ T.X₃ ↦ f.hom.app (op D) r) (kernel.condition T.g)
  obtain ⟨V,i,hbV,t,ht⟩ := h D _ hr b hb
  refine ⟨V,i,⟨t,?_⟩,hbV⟩
  have hm : Mono k.hom := (sheafToPresheaf _ _).map_mono k
  apply (AddCommGrpCat.mono_iff_injective (k.hom.app (op V))).mp inferInstance
  have hq : q ≫ k = T.f := kernel.lift_ι T.g T.f T.zero
  have hqV := congrArg (fun f : T.X₁ ⟶ T.X₂ ↦ f.hom.app (op V) t) hq
  exact hqV.trans (ht.trans (ConcreteCategory.congr_hom
    (k.hom.naturality (homOfLE i).op) r).symm)

end ComplexGeometry.DirectImage
