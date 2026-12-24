import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFlowInject

/-! The Euler cardinalities imply that each circulation is a difference
of face potentials, without assuming a topological realization. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m : ℕ} (c : FiniteLabelledContour V n) (p : c.OppositeCornerPairing)

theorem system_surjective (hn : n = 2 * m) (hv : Nat.card V = m + 1) :
    Function.Surjective (system c p) := by
  classical
  let : Finite V := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (Face c p)
  have hi := system_injective c p hn hv
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) ?_)).mp hi
  have hf := face_count c p hn
  rw [Nat.card_eq_fintype_card] at hv hf
  simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_self, Fintype.card_option,
    Fintype.card_fin]
  omega

def Potential (f y : Dart n → ℝ) : Prop :=
  (∀ d, y (c.vertexRotation p d) = y (dartFlip d)) ∧
  ∀ d, y d - y (dartFlip d) = f d

theorem potential_exists (hn : n = 2 * m) (hv : Nat.card V = m + 1) {f : Dart n → ℝ}
    (h : closed c f) : ∃ y, Potential c p f y := by
  obtain ⟨⟨x,y⟩, he⟩ := system_surjective c p hn hv (fun i => f (i, false), 0, 0)
  have hs := congrArg Prod.fst he
  have hd := (decompose c p h x y (congrFun hs)).2
  exact ⟨fun d => y (face c p d), fun d => congrArg y (face_rotate c p d), hd⟩

theorem Potential.constant {f y : Dart n → ℝ} (h : Potential c p f y)
    (hn : n = 2 * m) (hv : Nat.card V = m + 1)
    (x : Option V) (hx : ∀ d, c.dartVertex d = x → f d = 0)
    (u v : Dart n) (hu : c.dartVertex u = x) (hv' : c.dartVertex v = x) : y u = y v := by
  obtain ⟨k, rfl⟩ := (c.vertexRotation_orbit_iff_dartVertex p m hn hv u v).mpr (hu.trans hv'.symm)
  clear hv'
  suffices ∀ i, let d := ((c.vertexRotation p : Dart n → _)^[i]) u
      y u = y d ∧ c.dartVertex d = x from (this k).1
  intro i
  induction i with
  | zero => exact ⟨rfl, hu⟩
  | succ i ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply', h.1, c.vertexRotation_preserves_vertex]
    exact ⟨ih.1.trans (sub_eq_zero.mp ((h.2 _).trans (hx _ ih.2))), ih.2⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
