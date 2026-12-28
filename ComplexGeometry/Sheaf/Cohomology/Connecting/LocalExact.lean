module

public import ANNS.ChapterII.CechBaseDerived
public import Mathlib.Topology.Sheaves.AddCommGrpCat

/-!
# Local lifting at the middle term of an exact sequence
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology

namespace ComplexGeometry

namespace DirectImage

variable {X : TopCat.{0}} {T : ShortComplex (AbSheaf X)} {D : Opens X}

/-- At the middle of an exact sequence, a section in the kernel lifts
locally even if the first arrow is not a monomorphism. -/
theorem exists_local_preimage (h : T.Exact) (s : S T.X₂.obj D)
    (hs : T.g.hom.app (op D) s = 0) (b : X) (hb : b ∈ D) :
    ∃ (V : Opens X) (i : V ≤ D), b ∈ V ∧
      ∃ t : S T.X₁.obj V, T.f.hom.app (op V) t = res T.X₂.obj i s := by
  classical
  let k := CategoryTheory.Limits.kernel.ι T.g
  let q := CategoryTheory.Limits.kernel.lift T.g T.f T.zero
  have hqepi : Epi q := (ShortComplex.exact_iff_epi_kernel_lift T).mp h
  obtain ⟨r, hr⟩ := TopCat.Sheaf.sections_exact_of_left_exact
    (ShortComplex.exact_kernel T.g) (inferInstance : Mono k) s hs
  obtain ⟨V, i, ⟨t, ht⟩, hbV⟩ := (TopCat.Presheaf.isLocallySurjective_iff q.hom).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi q).mpr hqepi) D r b hb
  refine ⟨V, i, hbV, t, ?_⟩
  have hq : q ≫ k = T.f := CategoryTheory.Limits.kernel.lift_ι T.g T.f T.zero
  have hqV := congrArg (fun φ : T.X₁ ⟶ T.X₂ ↦ φ.hom.app (op V) t) hq
  have hk := congrArg (fun φ ↦ φ r) (k.hom.naturality (homOfLE i).op)
  change k.hom.app (op V) ((CategoryTheory.Limits.kernel T.g).obj.map (homOfLE i).op r) = _ at hk
  change k.hom.app (op V) (q.hom.app (op V) t) = T.f.hom.app (op V) t at hqV
  change q.hom.app (op V) t = (CategoryTheory.Limits.kernel T.g).obj.map (homOfLE i).op r at ht
  rw [← hqV, ht, hk]
  change T.X₂.obj.map (homOfLE i).op (k.hom.app (op D) r) = _
  rw [hr]
  rfl

end DirectImage

end ComplexGeometry
