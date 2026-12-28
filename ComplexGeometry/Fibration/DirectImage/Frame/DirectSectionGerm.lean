module

public import ComplexGeometry.Fibration.DirectImage.Frame.DirectStalkCoefficients
public import ComplexGeometry.Sheaf.Support.FiniteSupport

/-!
# The germs of a section represented in a finite direct image
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits LineCocycle holomorphicGerms

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M} {x : M}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ B]

namespace LineCocycle

variable {κ : Type*} (K : LineCocycle E M κ) [T2Space B]
  (hc : IsClosedMap i) (hf : ∀ z, (i ⁻¹' {z}).Finite)

theorem stalkEquiv_global (s : K.sections) (x : M) :
    K.stalkEquiv x (moduleGerm K.moduleSheaf (Opens.mem_top x) (K.sectionsTopEquiv s)) =
      sectionGerm s x := by
  have h : RepresentsCoeff (L := K)
      (moduleGerm K.moduleSheaf (Opens.mem_top x) (K.sectionsTopEquiv s))
      (K.coeff s.val (K.indexAt x)) :=
    ⟨⊤,Opens.mem_top x,K.sectionsTopEquiv s,rfl,fun y ↦ rfl⟩
  exact h.stalkCoeff_eq (K.mem_sections_iff_at_index.mp s.property x)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem exists_section_of_direct_image
    (v : moduleCohomology ((holomorphicPushforward hi).obj (K.pullback hi).moduleSheaf) 0) :
    ∃ t : (K.pullback hi).sections, ∀ z, ∀ b : ↥(i ⁻¹' {z}),
      K.directStalkCoeffEquiv hi hc (hf z)
        (cohomologyZeroGerm _ z v) b = sectionGerm t b.val := by
  obtain ⟨t,ht⟩ := (K.pullback hi).sectionsTopEquiv.surjective
    (moduleCohomologyZero _ v)
  refine ⟨t,?_⟩
  intro z b
  let A := (K.pullback hi).moduleSheaf
  have he : i b.val = z := b.property
  refine (congrArg ((K.pullback hi).stalkEquiv b.val)
    (directStalkComponent_germ hi A he (Opens.mem_top z)
      (moduleCohomologyZero ((holomorphicPushforward hi).obj A) v))).trans ?_
  exact (congrArg (fun s : (K.pullback hi).sectionsOn ⊤ ↦ (K.pullback hi).stalkEquiv b.val
    (moduleGerm A (Opens.mem_top b.val) s)) ht.symm).trans
    ((K.pullback hi).stalkEquiv_global t b.val)

end LineCocycle

end ComplexGeometry
