module

import ComplexGeometry.Manifold.OneForm.Integral.SmoothPeriodCorrection
import ComplexGeometry.Manifold.Covering.Basic
public import ComplexGeometry.Manifold.OneForm.Cohomology.ClosedOneForm
public import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormPeriod
public import ComplexGeometry.Topology.Period.Cocycle.PeriodPotential

/-!
# Every real character is a period

The universal covering realizes a homomorphism on integral singular
homology by a potential with constant shifts. The correction on the
base leaves the monodromy differences unchanged.
-/

@[expose] public noncomputable section

open Function Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

variable {E M T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace T]
  {p : T → M} {L : FirstHomology M →+ ℝ} {v : T → ℝ}

theorem IsCoverPeriod.sub_comp {hp : IsCoveringMap p} (h : IsCoverPeriod hp v L) (b : M → ℝ) :
    IsCoverPeriod hp (v - b ∘ p) L := by
  intro x e a
  have he : p e.val = x := e.property
  have he' : p (hp.monodromy a.asHom e).val = x := (hp.monodromy a.asHom e).property
  rw [h x e a,Pi.sub_apply,Pi.sub_apply,comp_apply,comp_apply,he,he',sub_sub_sub_cancel_right]

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem HasPeriodPotential.exists_closed_form (h : HasPeriodPotential L) :
    ∃ α : RealOneForm E M, α.Closed ∧ α.IsPeriod L := by
  obtain ⟨T,_,G,_,_,p,hp,v,hv,hs⟩ := h
  let D := CoverBranches.ofQuotient hp
  obtain ⟨b,hb⟩ := D.exists_smooth_correction (E := E) hs
  let f (i : M) := (v ∘ D.lift i) - b
  let α : RealOneForm E M := fun x ↦ mvfderiv 𝓘(ℝ,E) (f x) x
  have hf {i x : M} (hi : x ∈ D.domain i) : α.HasPrimitiveAt (f i) x := by
    filter_upwards [(D.domain i).isOpen.eventually_mem hi] with y hy
    refine ⟨hb _ _ hy,?_⟩
    obtain ⟨r,hr⟩ := D.exists_local_shift hs hy (D.mem y)
    symm
    apply RealOneForm.deriv_eq_of_const_add (f := f i) (g := f y) (r := r) (hb _ _ hy)
    filter_upwards [hr] with t ht
    simp only [f,Pi.sub_apply,comp_apply,ht,add_sub_assoc]
  have hl : α.LocallyExact := fun x ↦ ⟨_,hf (D.mem x)⟩
  refine ⟨α,hl.closed,RealOneForm.IsPeriod.of_cover hp.surjective ?_ (hv.sub_comp b)⟩
  intro z
  let i := p z
  obtain ⟨r,hr⟩ := hs (D.coord i z)
  refine ⟨_,(hf (D.mem i)).const_add r,?_⟩
  filter_upwards [D.eventually_coord (z := z) (D.mem i),
    hp.continuous.continuousAt.eventually ((D.domain i).isOpen.eventually_mem (D.mem i))]
    with t ht hi
  have he := D.coord_smul (z := t) hi
  rw [ht] at he
  have ht' := hr (D.lift i (p t))
  rw [he] at ht'
  simp only [f,Pi.sub_apply,comp_apply,ht',add_sub_assoc]

theorem exists_closed_form_of_character (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [ConnectedSpace M]
    (L : FirstHomology M →+ ℝ) : ∃ α : RealOneForm E M, α.Closed ∧ α.IsPeriod L :=
  (hasPeriodPotential_of_real_model E L).exists_closed_form

end ComplexGeometry
