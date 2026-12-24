import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeSpecialization

/-! The simultaneous complement of the detected branches is smooth near the centre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing

open Forget.Fibre.Jet Polynomial PencilSlice
local notation "k" => Spec (CommRingCat.of ℂ)

open SmoothingDensity Filter
open scoped _root_.Topology
local notation "o" => IsLocalRing.closedPoint ℂ
variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection

attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat finite_bad

variable [IsAffine S] {d : ℕ} {s : Model d → Point S} {x : Model d}

theorem punctured_smooth (hs : AnalyticPoints s x)
    (f : Nodes F (s x) → Model d → ℂ)
    (h : ∀ a, Detects F (x := x) (s := s) a.val (f a)) :
    ∀ᶠ y in 𝓝 x, (∀ a, f a y ≠ 0) → Smooth (pullback.snd p (s y)) := by
  classical
  by_contra! hn
  let B := {y | (∀ a, f a y ≠ 0) ∧ ¬ Smooth (pullback.snd p (s y))}
  let _ : (𝓝 x ⊓ principal B).NeBot := frequently_iff_neBot.mp hn
  let l := Ultrafilter.of (𝓝 x ⊓ principal B)
  have hl : (l : Filter (Model d)) ≤ 𝓝 x := (Ultrafilter.of_le _).trans inf_le_left
  have hb : ∀ᶠ y in (l : Filter (Model d)), y ∈ B := by
    apply Eventually.filter_mono ((Ultrafilter.of_le _).trans inf_le_right)
    exact eventually_mem_set.mpr (mem_principal_self B)
  obtain ⟨y,hy⟩ := hb.exists
  let _ : Nonempty (Point (bad F)) := ⟨(node_of_singular F (s y) hy.2).some.val⟩
  let w (y : Model d) := Classical.epsilon fun u : Point (bad F) => u ≫ projection F = s y
  have hw : ∀ᶠ y in (l : Filter (Model d)), w y ≫ projection F = s y := by
    filter_upwards [hb] with y hy
    obtain ⟨a⟩ := node_of_singular F (s y) hy.2
    exact Classical.epsilon_spec (show ∃ u : Point (bad F), u ≫ projection F = s y from
      ⟨a.val,a.property⟩)
  let _ : IsAffine (bad F) := isAffine_of_isAffineHom (projection F)
  have hL : PointLimit s l (s x) :=
    fun r => ((hs.self_of_nhds r).continuousAt.tendsto).mono_left hl
  obtain ⟨a,ha,he⟩ := finite_limit (projection F) (w := w)
    (hL.congr (hw.mono fun _ h => h.symm))
  obtain ⟨y,hy,h₀⟩ := (hb.and (h ⟨a,he⟩ l w hl ha hw)).exists
  exact hy.1 _ h₀

omit [IsAffine S] in
theorem node_injective (b : S ⟶ k) [LocallyOfFiniteType b] (r : Point S)
    (hr : r ≫ b = 𝟙 _) :
    Function.Injective (fun a : Nodes F r => inc F (a.val o)) := by
  let e : Nodes F r → {u : Point (bad F) // u ≫ projection F ≫ b = 𝟙 _} :=
    fun a => ⟨a.val,by rw [← Category.assoc,a.property,hr]⟩
  intro a c hac
  have he : e a = e c :=
    (pointEquivClosedPoint (projection F ≫ b)).injective
      (Subtype.ext ((inc F).isClosedEmbedding.injective hac))
  have eg := congrArg Subtype.val he
  exact Subtype.ext eg

omit [IsAffine S] in
theorem marked_node (r : Point S) (a : Nodes F r) :
    ∃ z : k ⟶ pullback p r, z ≫ pullback.snd p r = 𝟙 _ ∧
      z ≫ pullback.fst p r = a.val ≫ inc F ∧ ¬ SmoothAt (pullback.snd p r) (z o) := by
  let y := a.val ≫ inc F
  have he : y ≫ p = r := (Category.assoc _ _ _).trans a.property
  have hn : y o ∉ (p).smoothLocus := by
    have h : y o ∈ Set.range (inc F) := ⟨_,rfl⟩
    rw [inc_range] at h
    exact h
  have aux (t : Point S) (ht : y ≫ p = t) :
      ∃ z : k ⟶ pullback p t, z ≫ pullback.snd p t = 𝟙 _ ∧
        z ≫ pullback.fst p t = y ∧ ¬ SmoothAt (pullback.snd p t) (z o) := by
    subst t
    exact ⟨_,pullback.lift_snd _ _ _,pullback.lift_fst _ _ _,nonsmooth_fibre_mark F y hn⟩
  exact aux r he


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
