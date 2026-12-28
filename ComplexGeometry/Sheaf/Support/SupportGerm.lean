module

public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame
public import Oka.ModuleSupport
import Oka.FiniteSections

/-!
# Closed support and nonzero germs of finite type modules

On a finite type sheaf the closed support can be tested by one
section whose restriction to every neighbourhood is nonzero.
-/

public section

open CategoryTheory Opposite Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))

theorem mem_moduleSupport_iff (hN : N.IsFiniteType) (x : X) :
    x ∈ Oka.Grauert.moduleSupport N ↔
      ∃ U : Opens X, x ∈ U ∧ ∃ s : onOpen N U,
        ∀ V : Opens X, ∀ i : V ≤ U, x ∈ V → restrict N i s ≠ 0 := by
  classical
  constructor
  · intro hx
    obtain ⟨U, hxU, I, hI, gens, hgen⟩ := Oka.SiteSections.getSections N hN x
    let _ : Fintype I := hI
    by_contra hn
    have hvan (i : I) : ∃ V : Opens X, ∃ hVU : V ≤ U, x ∈ V ∧
        restrict N hVU (gens i) = 0 := by
      by_contra hz
      apply hn
      refine ⟨U, hxU, gens i, ?_⟩
      intro V hVU hxV hzero
      exact hz ⟨V, hVU, hxV, hzero⟩
    choose V hVU hxV hz using hvan
    have hnear : ∀ᶠ y in 𝓝 x, y ∈ U ∧ ∀ i, y ∈ V i := by
      filter_upwards [U.isOpen.mem_nhds hxU,
        Filter.eventually_all.mpr (fun i ↦ (V i).isOpen.mem_nhds (hxV i))] with y hy hy'
      exact ⟨hy, hy'⟩
    obtain ⟨Wset, hWsub, hWopen, hxW⟩ := mem_nhds_iff.mp hnear
    let W : Opens X := ⟨Wset, hWopen⟩
    have hWU : W ≤ U := fun y hy ↦ (hWsub hy).1
    have hWV (i : I) : W ≤ V i := fun y hy ↦ (hWsub hy).2 i
    apply hx
    refine ⟨W, hxW, ?_⟩
    intro P hPW t
    have hlocal (y : P) : ∃ (Q : Opens X) (hQP : Q ≤ P), y.val ∈ Q ∧
        restrict N hQP t = 0 := by
      obtain ⟨Q, hQP, hQU, hyQ, coeff, he⟩ := hgen P (hPW.trans hWU) t y.val y.property
      have hgenzero (i : I) : restrict N hQU (gens i) = 0 := by
        have hQVi : Q ≤ V i := hQP.trans (hPW.trans (hWV i))
        have hh := congrArg (restrict N hQVi) (hz i)
        have heq := restrict_restrict N hQVi (hVU i) (gens i)
        have hz0 : restrict N hQVi (0 : onOpen N (V i)) = 0 := map_zero _
        exact heq.symm.trans (hh.trans hz0)
      refine ⟨Q, hQP, hyQ, ?_⟩
      have hezero (i : I) : Oka.SiteSections.res N (homOfLE hQU) (gens i) = 0 := hgenzero i
      simp only [hezero, smul_zero, Finset.sum_const_zero] at he
      exact he.symm
    choose Q hQP hyQ hzQ using hlocal
    apply eq_of_locally_eq N Q hQP
    · intro y hy
      exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hyQ ⟨y, hy⟩⟩
    · intro y
      exact (hzQ y).trans (map_zero (restrict N (hQP y))).symm
  · rintro ⟨U, hxU, s, hs⟩ hzero
    obtain ⟨V, hxV, hV⟩ := hzero
    let W := U ⊓ V
    have hxW : x ∈ W := ⟨hxU, hxV⟩
    exact hs W inf_le_left hxW (hV inf_le_right _)

end ComplexGeometry.HolomorphicModule
