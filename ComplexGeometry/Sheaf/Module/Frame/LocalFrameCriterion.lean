module

import ComplexGeometry.Sheaf.Module.Frame.FrameCoefficient
public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame

/-!
# Checking a frame on an open cover
-/

public section

open CategoryTheory Opposite Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V : Opens X} {s : onOpen N U}

set_option backward.isDefEq.respectTransparency false in
theorem isFrame_of_locally_isFrame
    (h : ∀ x : U, ∃ V : Opens X, ∃ e : V ≤ U, x.val ∈ V ∧
      IsFrame N (restrict N e s)) :
    IsFrame N s := by
  classical
  have hres {T Q : Opens X} (j : T ≤ Q) (g : HolomorphicFunction E Q) :
      restrict (SheafOfModules.unit (holomorphicStructureSheaf E X)) j g = holomorphicRestrict j g := by
    change (show HolomorphicFunction E T from restrict (SheafOfModules.unit (holomorphicStructureSheaf E X)) j g) = _
    ext x
    rfl
  choose W e hw hframe using h
  intro V v
  let A (x : V) : Opens X := V ⊓ W ⟨x.val, v x.property⟩
  have av (x : V) : A x ≤ V := inf_le_left
  have au (x : V) : A x ≤ U := (av x).trans v
  have hc : V ≤ iSup A := by
    intro x hx
    exact le_iSup A ⟨x, hx⟩ ⟨hx, hw ⟨x, v hx⟩⟩
  have hf (x : V) : IsFrame N (restrict N (au x) s) :=
    by simpa only [restrict_restrict] using (hframe ⟨x.val, v x.property⟩).restrict inf_le_right
  constructor
  · intro g k he
    apply eq_of_locally_eq (N := SheafOfModules.unit (holomorphicStructureSheaf E X)) A av hc
    intro x
    apply (hf x le_rfl).1
    have hr := congrArg (restrict N (av x)) he
    simpa only [hres, map_smulₛₗ, restrict_restrict] using hr
  · intro t
    let c (x : V) : HolomorphicFunction E (A x) := (hf x).coeff le_rfl (restrict N (av x) t)
    have hrep (x : V) : c x • restrict N (au x) s = restrict N (av x) t := by
      simpa only [restrict_self] using (hf x).coeff_smul_frame le_rfl (restrict N (av x) t)
    have hcompat (x y : V) :
        restrict (SheafOfModules.unit (holomorphicStructureSheaf E X)) inf_le_left (c x) =
          restrict (SheafOfModules.unit (holomorphicStructureSheaf E X)) inf_le_right (c y) := by
      apply (hf x inf_le_left).1
      have hx := congrArg (restrict N (inf_le_left : A x ⊓ A y ≤ A x)) (hrep x)
      have hy := congrArg (restrict N (inf_le_right : A x ⊓ A y ≤ A y)) (hrep y)
      simp only [map_smulₛₗ, restrict_restrict] at hx hy
      simpa only [hres, restrict_restrict] using hx.trans hy.symm
    obtain ⟨g, hg, _⟩ := existsUnique_gluing (SheafOfModules.unit (holomorphicStructureSheaf E X)) A av hc c hcompat
    refine ⟨g, ?_⟩
    apply eq_of_locally_eq N A av hc
    intro x
    have hx := hrep x
    have hcoeff : holomorphicRestrict (av x) g = c x := by
      simpa only [hres] using hg x
    simpa only [map_smulₛₗ, restrict_restrict, hcoeff] using hx

end HolomorphicModule

end ComplexGeometry
