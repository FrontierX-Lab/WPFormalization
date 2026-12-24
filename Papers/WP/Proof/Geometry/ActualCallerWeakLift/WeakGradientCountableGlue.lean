import Papers.WP.Proof.Geometry.ActualCallerWeakLift.WeakGradientOpenCover
import Papers.WP.Proof.Geometry.ActualWeakGradient.WeakGradientUnique

/-! Weak gradients of the SAME function glue on a countable open cover.
The local derivatives are identified a.e. by the proved fundamental lemma;
the resulting global derivative is constructed, not assumed as an interface. -/

noncomputable section

open Set MeasureTheory Filter

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem weakGradientOn_countable_open_glue {I : Type*} [Countable I]
    (V : I → Set Plane) (hV : ∀ i, IsOpen (V i)) (f : Plane → ℂ)
    (gx gy : I → Plane → ℂ) (hw : ∀ i, WeakGradientOn (V i) f (gx i) (gy i)) :
    ∃ Gx Gy : Plane → ℂ, WeakGradientOn (⋃ i, V i) f Gx Gy ∧
      ∀ i, Gx =ᵐ[volume.restrict (V i)] gx i ∧ Gy =ᵐ[volume.restrict (V i)] gy i := by
  classical
  let Gx (x : Plane) : ℂ := if h : ∃ i, x ∈ V i then gx (Classical.choose h) x else 0
  let Gy (x : Plane) : ℂ := if h : ∃ i, x ∈ V i then gy (Classical.choose h) x else 0
  have hpair (i j : I) : ∀ᵐ x ∂volume.restrict (V i),
      x ∈ V j → gx i x = gx j x ∧ gy i x = gy j x := by
    have h := weakGradientOn_unique ((hV i).inter (hV j))
      (weakGradientOn_mono inter_subset_left (hw i))
      (weakGradientOn_mono inter_subset_right (hw j))
    have hx := (ae_restrict_iff' ((hV i).inter (hV j)).measurableSet).mp h.1
    have hy := (ae_restrict_iff' ((hV i).inter (hV j)).measurableSet).mp h.2
    filter_upwards [ae_restrict_of_ae hx, ae_restrict_of_ae hy,
      ae_restrict_mem (hV i).measurableSet] with x hx' hy' hi
    intro hj
    exact ⟨hx' ⟨hi, hj⟩, hy' ⟨hi, hj⟩⟩
  have hlocal (i : I) : Gx =ᵐ[volume.restrict (V i)] gx i ∧
      Gy =ᵐ[volume.restrict (V i)] gy i := by
    have hall : ∀ᵐ x ∂volume.restrict (V i),
        ∀ j, x ∈ V j → gx i x = gx j x ∧ gy i x = gy j x := ae_all_iff.mpr (hpair i)
    have hsame : ∀ᵐ x ∂volume.restrict (V i), Gx x = gx i x ∧ Gy x = gy i x := by
      filter_upwards [hall, ae_restrict_mem (hV i).measurableSet] with x hx hxi
      have hex : ∃ j, x ∈ V j := ⟨i, hxi⟩
      change (if h : ∃ j, x ∈ V j then gx (Classical.choose h) x else 0) = gx i x ∧
        (if h : ∃ j, x ∈ V j then gy (Classical.choose h) x else 0) = gy i x
      rw [dite_eq_left hex, dite_eq_left hex]
      have h := hx (Classical.choose hex) (Classical.choose_spec hex)
      exact ⟨h.1.symm, h.2.symm⟩
    exact ⟨hsame.mono (fun _ hx => hx.1), hsame.mono (fun _ hx => hx.2)⟩
  refine ⟨Gx, Gy, ?_, hlocal⟩
  apply weakGradientOn_iUnion_open V hV f Gx Gy
  intro i
  exact weakGradientOn_congr_gradient_ae (hw i) (hlocal i).1.symm (hlocal i).2.symm

end WP.V5.Stage1.FermiCollar
