module

public import ComplexGeometry.AnalyticSet.Hypersurface.LocalAssociation
public import ComplexGeometry.LineBundle.Section.Ratio

/-!
# Associated local equations from nonvanishing line maps
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι}
  {A : LineCocycle E X κ} {s : L.sections} {u : A.sections} {x : X}

theorem associated_of_hom (f : L.Hom A) (he : f.mapSections s = u) (hx : f.val x ≠ 0) :
    LocallyAssociatedAt E (L.coeff s.val (L.indexAt x)) (A.coeff u.val (A.indexAt x)) x := by
  let H := L.homLine A
  refine ⟨H.coeff f.val (H.indexAt x),H.mem_sections_iff_at_index.mp f.property x,?_,?_⟩
  · rwa [H.coeff_indexAt]
  filter_upwards [(L.domain (L.indexAt x)).isOpen.mem_nhds (L.mem_domain x)] with y hy
  have hn := L.factor_ne_zero (L.mem_domain y) hy
  rw [← he,show H.indexAt x = (L.indexAt x,A.indexAt x) from rfl,homLine_coeff]
  simp only [coeff,Hom.mapSections_apply]
  field_simp

theorem associated_of_power_factor {n : ℕ} (f : (L.power n).Hom A)
    (he : f.mapSections (L.powSection s n) = u) (hx : f.val x ≠ 0) :
    LocallyAssociatedAt E (fun y ↦ L.coeff s.val (L.indexAt x) y ^ n)
      (A.coeff u.val (A.indexAt x)) x := by
  have h := associated_of_hom f he hx
  have he' : (L.power n).coeff (L.powSection s n).val ((L.power n).indexAt x) =
      fun y ↦ L.coeff s.val (L.indexAt x) y ^ n := by
    funext y
    simp [coeff,power,mul_pow]
  rwa [he'] at h

theorem associated_of_both_ne_zero (hs : s.val x ≠ 0) (hu : u.val x ≠ 0) :
    LocallyAssociatedAt E (L.coeff s.val (L.indexAt x)) (A.coeff u.val (A.indexAt x)) x := by
  have h (J : LineCocycle E X ι) (v : J.sections) (hv : v.val x ≠ 0) :
      LocallyAssociatedAt E (fun _ ↦ 1) (J.coeff v.val (J.indexAt x)) x :=
    ⟨_,J.mem_sections_iff_at_index.mp v.property x,by rwa [J.coeff_indexAt],
      Eventually.of_forall fun y ↦ (mul_one _).symm⟩
  exact (h L s hs).symm.trans ⟨_,A.mem_sections_iff_at_index.mp u.property x,
    by rwa [A.coeff_indexAt],Eventually.of_forall fun y ↦ (mul_one _).symm⟩

end LineCocycle

end ComplexGeometry
