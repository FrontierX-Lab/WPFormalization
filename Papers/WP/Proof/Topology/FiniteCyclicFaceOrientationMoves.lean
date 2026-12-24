import Papers.WP.Proof.Topology.FiniteCyclicFaceOrientation
import Vendor.SurfaceClassification.FiniteCyclicNormalization

/-!
Coherent face orientations are preserved and reflected by the actual finite polygon moves.
The fresh P2 edge recovers the compatibility of the two child-face orientation choices.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace WP.Topology.FiniteCyclicFaceOrientation

open LeanEval.Topology.ClassificationOfSurfaces
open FiniteCyclicPresentation SurfaceCellComplex
open scoped BigOperators

theorem coeff_expandDart_old {n : ℕ} (a e : Fin n) (d : SignedDart (Fin n)) :
    coeff (P1.expandDart a d) e.castSucc = dartCoeff d e := by
  have hl : Fin.last n ≠ e.castSucc := Ne.symm (Fin.castSucc_ne_last e)
  cases d with
  | pos b =>
      by_cases h : b = a <;>
        simp_all [P1.expandDart, P1.firstSubedge, P1.freshEdge, coeff, dartCoeff]
  | neg b =>
      by_cases h : b = a <;>
        simp_all [P1.expandDart, P1.firstSubedge, P1.freshEdge, coeff, dartCoeff]

theorem coeff_expandDart_fresh {n : ℕ} (a : Fin n) (d : SignedDart (Fin n)) :
    coeff (P1.expandDart a d) (P1.freshEdge n) = dartCoeff d a := by
  cases d with
  | pos b =>
      by_cases h : b = a <;>
        simp_all [P1.expandDart, P1.firstSubedge, P1.freshEdge, coeff, dartCoeff]
  | neg b =>
      by_cases h : b = a <;>
        simp_all [P1.expandDart, P1.firstSubedge, P1.freshEdge, coeff, dartCoeff]

theorem coeff_expand_old {n : ℕ} (a e : Fin n) (w : List (SignedDart (Fin n))) :
    coeff (P1.expandWord a w) e.castSucc = coeff w e := by
  induction w with
  | nil => rfl
  | cons d w ih =>
      rw [P1.expandWord_cons, coeff_append, coeff_expandDart_old, ih, coeff_cons]

theorem coeff_expand_fresh {n : ℕ} (a : Fin n) (w : List (SignedDart (Fin n))) :
    coeff (P1.expandWord a w) (P1.freshEdge n) = coeff w a := by
  induction w with
  | nil => rfl
  | cons d w ih =>
      rw [P1.expandWord_cons, coeff_append, coeff_expandDart_fresh, ih, coeff_cons]

theorem p1_total_old (P : FiniteCyclicPresentation) (a e : P.Edge)
    (ε : (P1.expand P a).Face → Bool) :
    totalCoeff (P1.expand P a) ε e.castSucc =
      totalCoeff P (fun f => ε (P1.faceEquiv P a f)) e := by
  unfold totalCoeff
  symm
  exact Fintype.sum_equiv (P1.faceEquiv P a) _ _ (fun f => by
    rw [P1.expand_boundary, coeff_expand_old])

theorem p1_total_fresh (P : FiniteCyclicPresentation) (a : P.Edge)
    (ε : (P1.expand P a).Face → Bool) :
    totalCoeff (P1.expand P a) ε (P1.freshEdge P.edgeCount) =
      totalCoeff P (fun f => ε (P1.faceEquiv P a f)) a := by
  unfold totalCoeff
  symm
  exact Fintype.sum_equiv (P1.faceEquiv P a) _ _ (fun f => by
    rw [P1.expand_boundary, coeff_expand_fresh])

theorem p1_coherent_iff (P : FiniteCyclicPresentation) (a : P.Edge) :
    Coherent (P1.expand P a) ↔ Coherent P := by
  constructor
  · rintro ⟨ε, hε⟩
    refine ⟨fun f => ε (P1.faceEquiv P a f), fun e he => ?_⟩
    rw [← p1_total_old]
    exact hε _ ((P1.edgeMultiplicity_expand_castSucc P a e).symm.trans he)
  · rintro ⟨ε, hε⟩
    let η := fun q => ε ((P1.faceEquiv P a).symm q)
    refine ⟨η, fun e => ?_⟩
    refine Fin.lastCases ?_ (fun b => ?_) e
    · intro he
      apply (p1_total_fresh P a η).trans
      simpa only [η, (P1.faceEquiv P a).symm_apply_apply] using
        hε a ((P1.edgeMultiplicity_expand_freshEdge P a).trans he)
    · intro he
      rw [p1_total_old]
      simpa only [η, (P1.faceEquiv P a).symm_apply_apply] using
        hε b ((P1.edgeMultiplicity_expand_castSucc P a b).trans he)

theorem coeff_retain_old {n : ℕ} (w : List (SignedDart (Fin n))) (e : Fin n) :
    coeff (P2.retainWord w) e.castSucc = coeff w e := by
  induction w with
  | nil => rfl
  | cons d w ih =>
      cases d <;> simp_all [P2.retainWord, P1.castSuccDart, coeff, dartCoeff]

theorem coeff_retain_fresh {n : ℕ} (w : List (SignedDart (Fin n))) :
    coeff (P2.retainWord w) (Fin.last n) = 0 := by
  induction w with
  | nil => rfl
  | cons d w ih =>
      cases d <;> simp_all [P2.retainWord, P1.castSuccDart, coeff, dartCoeff]

theorem coeff_stored {α : Type*} [DecidableEq α] (b : Bool)
    (w : List (SignedDart α)) (e : α) :
    coeff (P2.storedWord b w) e = sign b * coeff w e := by
  cases b <;> simp [P2.storedWord, sign, coeff_inverse]

theorem p2_coeff_selected_old (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (e : P.Edge) :
    coeff ((P2.split P cut).boundary (P2.oldFace P cut cut.face.face)) e.castSucc =
      sign cut.face.orientation * coeff cut.left e := by
  rw [P2.split_boundary_selected, P2.selectedBoundary, coeff_stored,
    P2.selectedOrientedBoundary, coeff_append, coeff_retain_old]
  have hl : P2.freshEdge P ≠ e.castSucc := Ne.symm (Fin.castSucc_ne_last e)
  simp [coeff, dartCoeff, hl]

theorem p2_coeff_right_old (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (e : P.Edge) :
    coeff ((P2.split P cut).boundary (P2.rightFace P cut)) e.castSucc =
      sign cut.face.orientation * coeff cut.right e := by
  rw [P2.split_boundary_right, P2.rightBoundary, coeff_stored,
    P2.rightOrientedBoundary, coeff_cons, coeff_retain_old]
  have hl : P2.freshEdge P ≠ e.castSucc := Ne.symm (Fin.castSucc_ne_last e)
  simp [dartCoeff, hl]

theorem p2_coeff_untouched_old (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (f : P.Face) (hf : f ≠ cut.face.face) (e : P.Edge) :
    coeff ((P2.split P cut).boundary (P2.oldFace P cut f)) e.castSucc =
      coeff (P.boundary f) e := by
  rw [P2.split_boundary_old_of_ne P cut hf, coeff_retain_old]

theorem p2_coeff_selected_fresh (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    coeff ((P2.split P cut).boundary (P2.oldFace P cut cut.face.face)) (P2.freshEdge P) =
      sign cut.face.orientation := by
  rw [P2.split_boundary_selected, P2.selectedBoundary, coeff_stored,
    P2.selectedOrientedBoundary, coeff_append]
  change sign cut.face.orientation * (coeff (P2.retainWord cut.left) (Fin.last P.edgeCount) +
    coeff [.pos (Fin.last P.edgeCount)] (Fin.last P.edgeCount)) = _
  rw [coeff_retain_fresh]
  simp [coeff, dartCoeff]

theorem p2_coeff_right_fresh (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    coeff ((P2.split P cut).boundary (P2.rightFace P cut)) (P2.freshEdge P) =
      -sign cut.face.orientation := by
  rw [P2.split_boundary_right, P2.rightBoundary, coeff_stored,
    P2.rightOrientedBoundary, coeff_cons]
  simp [P2.freshEdge, P1.freshEdge, coeff_retain_fresh, dartCoeff]

theorem p2_coeff_untouched_fresh (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (f : P.Face) (hf : f ≠ cut.face.face) :
    coeff ((P2.split P cut).boundary (P2.oldFace P cut f)) (P2.freshEdge P) = 0 := by
  rw [P2.split_boundary_old_of_ne P cut hf]
  exact coeff_retain_fresh _

theorem sum_p2_faces (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (v : (P2.split P cut).Face → ℤ) :
    ∑ q, v q = (∑ f : P.Face, v (P2.oldFace P cut f)) + v (P2.rightFace P cut) := by
  calc
    _ = ∑ q : Fin (P.faces.length + 1), v (P2.faceEquiv P cut q) := by
      symm
      exact Fintype.sum_equiv (P2.faceEquiv P cut) _ _ (fun _ => rfl)
    _ = _ := Fin.sum_univ_castSucc _

theorem sum_p2_conserve (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (v : (P2.split P cut).Face → ℤ) (w : P.Face → ℤ)
    (hu : ∀ f, f ≠ cut.face.face → v (P2.oldFace P cut f) = w f)
    (hs : v (P2.oldFace P cut cut.face.face) + v (P2.rightFace P cut) = w cut.face.face) :
    ∑ q, v q = ∑ f, w f := by
  rw [sum_p2_faces]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ cut.face.face)]
  rw [add_assoc, hs]
  have he : ∑ f ∈ Finset.univ.erase cut.face.face, v (P2.oldFace P cut f) =
      ∑ f ∈ Finset.univ.erase cut.face.face, w f := by
    apply Finset.sum_congr rfl
    intro f hf
    exact hu f (Finset.mem_erase.mp hf).1
  rw [he, Finset.sum_erase_add _ _ (Finset.mem_univ cut.face.face)]

theorem p2_total_old (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (ε : (P2.split P cut).Face → Bool)
    (hε : ε (P2.rightFace P cut) = ε (P2.oldFace P cut cut.face.face)) (e : P.Edge) :
    totalCoeff (P2.split P cut) ε e.castSucc =
      totalCoeff P (fun f => ε (P2.oldFace P cut f)) e := by
  unfold totalCoeff
  apply sum_p2_conserve P cut
  · intro f hf
    rw [p2_coeff_untouched_old P cut f hf]
  · rw [p2_coeff_selected_old, p2_coeff_right_old, hε]
    have hcut := coeff_perm cut.boundary_rotated.perm e
    rw [coeff_oriented, coeff_append] at hcut
    calc
      _ = sign (ε (P2.oldFace P cut cut.face.face)) * sign cut.face.orientation *
          (coeff cut.left e + coeff cut.right e) := by ring
      _ = sign (ε (P2.oldFace P cut cut.face.face)) *
          ((sign cut.face.orientation * sign cut.face.orientation) *
            coeff (P.boundary cut.face.face) e) := by rw [← hcut]; ring
      _ = _ := by rw [sign_square, one_mul]

theorem p2_total_fresh (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (ε : (P2.split P cut).Face → Bool) :
    totalCoeff (P2.split P cut) ε (P2.freshEdge P) = sign cut.face.orientation *
      (sign (ε (P2.oldFace P cut cut.face.face)) - sign (ε (P2.rightFace P cut))) := by
  unfold totalCoeff
  rw [sum_p2_faces]
  have hsum : (∑ f : P.Face, sign (ε (P2.oldFace P cut f)) *
      coeff ((P2.split P cut).boundary (P2.oldFace P cut f)) (P2.freshEdge P)) =
      sign (ε (P2.oldFace P cut cut.face.face)) * sign cut.face.orientation := by
    rw [Finset.sum_eq_single cut.face.face]
    · rw [p2_coeff_selected_fresh]
    · intro f _ hf
      rw [p2_coeff_untouched_fresh P cut f hf, mul_zero]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [hsum, p2_coeff_right_fresh]
  ring

theorem p2_coherent_iff (P : FiniteCyclicPresentation) (cut : P2Cut P) :
    Coherent (P2.split P cut) ↔ Coherent P := by
  constructor
  · rintro ⟨ε, hε⟩
    have hfresh := hε (P2.freshEdge P) (P2.edgeMultiplicity_split_freshEdge P cut)
    rw [p2_total_fresh] at hfresh
    have hsign := (mul_eq_zero.mp hfresh).resolve_left (sign_ne_zero _)
    have hbits := sign_injective (sub_eq_zero.mp hsign)
    refine ⟨fun f => ε (P2.oldFace P cut f), fun e he => ?_⟩
    rw [← p2_total_old P cut ε hbits.symm]
    exact hε _ ((P2.edgeMultiplicity_split_castSucc P cut e).symm.trans he)
  · rintro ⟨ε, hε⟩
    let η := fun q => ε (P2.collapseFace P cut q)
    have hbits : η (P2.rightFace P cut) = η (P2.oldFace P cut cut.face.face) := by
      simp only [η, P2.collapseFace_rightFace, P2.collapseFace_oldFace]
    refine ⟨η, fun e => ?_⟩
    refine Fin.lastCases ?_ (fun b => ?_) e
    · intro _he
      apply (p2_total_fresh P cut η).trans
      rw [hbits, sub_self, mul_zero]
    · intro he
      rw [p2_total_old P cut η hbits]
      simpa only [η, P2.collapseFace_oldFace] using
        hε b ((P2.edgeMultiplicity_split_castSucc P cut b).trans he)

theorem subdivisionStep_coherent_iff {P Q : FiniteCyclicPresentation}
    (h : SubdivisionStep P Q) : Coherent P ↔ Coherent Q := by
  rcases h with hIso | hrest
  · obtain ⟨e⟩ := hIso
    exact signed_coherent_iff e
  · rcases hrest with hP1 | hP2
    · obtain ⟨a, ⟨e⟩⟩ := hP1
      exact (p1_coherent_iff P a).symm.trans (signed_coherent_iff e)
    · obtain ⟨cut, _hcut, ⟨e⟩⟩ := hP2
      exact (p2_coherent_iff P cut).symm.trans (signed_coherent_iff e)

theorem subdivides_coherent_iff {P Q : FiniteCyclicPresentation}
    (h : Subdivides P Q) : Coherent P ↔ Coherent Q := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (subdivisionStep_coherent_iff hstep)

theorem commonSubdivision_coherent_iff {P Q : FiniteCyclicPresentation}
    (h : HasCommonSubdivision P Q) : Coherent P ↔ Coherent Q := by
  obtain ⟨R, hP, hQ⟩ := h
  exact (subdivides_coherent_iff hP).trans (subdivides_coherent_iff hQ).symm

theorem normalizationStep_coherent_iff {P Q : ValidPresentation}
    (h : NormalizationStep P Q) : Coherent P.presentation ↔ Coherent Q.presentation := by
  cases h with
  | commonSubdivision hc => exact commonSubdivision_coherent_iff hc
  | unoriented hu =>
      rcases hu with hf | hb
      · obtain ⟨e⟩ := hf
        exact unoriented_coherent_iff e
      · obtain ⟨e⟩ := hb
        exact (unoriented_coherent_iff e).symm
  | oneSidedP2 cut _ => exact (p2_coherent_iff P.presentation cut).symm

theorem normalizationEquivalent_coherent_iff {P Q : ValidPresentation}
    (h : NormalizationEquivalent P Q) : Coherent P.presentation ↔ Coherent Q.presentation := by
  induction h with
  | rel _ _ hs => exact normalizationStep_coherent_iff hs
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ hP hQ => exact hP.trans hQ

end WP.Topology.FiniteCyclicFaceOrientation
