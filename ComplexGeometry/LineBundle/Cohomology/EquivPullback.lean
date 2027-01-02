module

import ComplexGeometry.LineBundle.Modification.HartogsUnit
import ComplexGeometry.Sheaf.Coherent.FiniteCohomologyZero
public import ComplexGeometry.LineBundle.Cohomology.Basic
public import ComplexGeometry.LineBundle.Pullback.PullbackUnit
import ComplexGeometry.LineBundle.Modification.HartogsPullback

/-!
# Cohomology of a line bundle under a biholomorphism
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory

variable {E F : Type*} {X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y]

  (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y) {ι : Type*} (L : LineCocycle F Y ι)

theorem isIso_pullbackUnit_of_equiv : IsIso (L.pullbackUnit φ.contMDiff) := by
  apply L.isIso_pullbackUnit_of_bijective
  intro U
  constructor
  · intro a b h
    apply Subtype.ext
    funext y
    let z : fiberTube φ.continuous U := ⟨φ.symm y,by
      change φ (φ.symm y) ∈ U
      rw [φ.apply_symm_apply]
      exact y.property⟩
    have hz : tubeProjection φ.continuous U z = y := Subtype.ext (φ.apply_symm_apply _)
    simpa only [pullbackOn_apply,hz] using congrFun (congrArg Subtype.val h) z
  · intro t
    let f : X → ℂ :=
      Function.extend (Subtype.val : fiberTube φ.continuous U → X) t.val (fun _ ↦ 0)
    have hft : f ∘ (Subtype.val : fiberTube φ.continuous U → X) = t.val :=
      funext (Subtype.val_injective.extend_apply t.val (fun _ ↦ 0))
    have hf := (mem_sectionsOn_iff_coeff (L.pullback φ.contMDiff)).mp (hft ▸ t.property)
    have ht : (f ∘ φ.symm) ∘ (Subtype.val : U → Y) ∈ L.sectionsOn U := by
      apply L.mem_sectionsOn_iff_coeff.mpr
      intro i
      have hh : MapsTo φ.symm ((U : Set Y) ∩ L.domain i)
          (↑(fiberTube φ.continuous U) ∩ ↑((L.pullback φ.contMDiff).domain i)) := by
        intro y hy
        change φ (φ.symm y) ∈ (U : Set Y) ∩ L.domain i
        rwa [φ.apply_symm_apply]
      apply ((hf i).comp φ.symm.contMDiff.contMDiffOn hh).congr
      intro y _
      simp [coeff,pullback]
    refine ⟨⟨_,ht⟩,?_⟩
    apply Subtype.ext
    funext z
    change f (φ.symm (φ z.val)) = _
    rw [φ.symm_apply_apply]
    exact congrFun hft z

variable [T2Space X]

theorem exists_cohomologyEquiv_of_equiv :
    ∃ e : ∀ q : ℕ, L.cohomology q ≃ₗ[ℂ] (L.pullback φ.contMDiff).cohomology q,
      ∀ x : L.cohomology 0,
        (L.pullback φ.contMDiff).cohomologyZero (e 0 x) = L.pullbackSections φ.contMDiff (L.cohomologyZero x) := by
  let := L.isIso_pullbackUnit_of_equiv φ
  have hf (y : Y) : (φ ⁻¹' {y}).Finite :=
    (finite_singleton y).preimage φ.injective.injOn
  let f := finiteDirectImageEquiv φ.contMDiff φ.toHomeomorph.isClosedMap hf
    (L.pullback φ.contMDiff).moduleSheaf
  let e := fun q ↦ (moduleCohomologyEquiv q (asIso (L.pullbackUnit φ.contMDiff))).trans (f q).symm
  refine ⟨e,fun x ↦ ?_⟩
  have h := finiteDirectImageEquiv_zero φ.contMDiff φ.toHomeomorph.isClosedMap hf
    (L.pullback φ.contMDiff).moduleSheaf (e 0 x)
  have he : f 0 (e 0 x) = moduleCohomologyMap 0 (L.pullbackUnit φ.contMDiff) x :=
    LinearEquiv.apply_symm_apply _ _
  rw [show finiteDirectImageEquiv _ _ _ _ 0 (e 0 x) = _ from he,
    moduleCohomologyZero_naturality] at h
  apply (L.pullback φ.contMDiff).sectionsTopEquiv.injective
  simp only [cohomologyZero,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  change moduleCohomologyZero (L.pullback φ.contMDiff).moduleSheaf _ = _
  rw [← h]
  let t : L.sectionsOn ⊤ := moduleCohomologyZero L.moduleSheaf x
  refine (L.pullbackUnit_app φ.contMDiff (U := ⊤) t).trans ?_
  change L.pullbackOn φ.contMDiff ⊤ t =
    L.pullbackOn φ.contMDiff ⊤ (L.sectionsTopEquiv (L.sectionsTopEquiv.symm t))
  rw [LinearEquiv.apply_symm_apply]

end ComplexGeometry.LineCocycle
