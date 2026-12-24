import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMongePiece

/-! Only the first-record chain can carry ordinary current away from the given path. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m : ℕ} {c : FiniteLabelledContour V n}
    {p : c.OppositeCornerPairing} {f y : Dart n → ℝ} {i j k a b : Fin n}
    {l q : List (Dart n)} {u v : Option V}

theorem Closes.support (h : Closes c l a j k f) (hf : f (i, false) ≠ 0) :
    current l (i, false) ≠ 0 ∨ i = j ∨ first c i := by
  by_contra! he
  apply hf
  simp [h i, he.1, he.2.1, chargeAt, he.2.2]

theorem Traversal.clear (g : Traversal c l a j k) (h : Closes c l a j k f)
    (ho : ¬Occurs c l (vertex c a) (vertex c j) u) : Clear c f u := by
  have hr := g.2.2.2.2
  constructor
  · intro i hi hf
    subst u
    rcases h.support hf with he | rfl | hx
    · exact (ho (hr.occurs_support he).1).elim
    · exact (ho hr.occurs_end).elim
    · exact hx
  intro i d hi ht hf
  subst u
  rcases h.support hf with he | rfl | hx
  · have hh := (hr.occurs_support he).2
    have hv : c.dartVertex (dartFlip (d, false)) = vertex c i := by
      change (c.target d).map c.vertex = _
      rw [ht]
      rfl
    exact (ho (by rwa [hv] at hh)).elim
  · exact Or.inr (by rw [Option.some.inj (ht.symm.trans g.2.1)]; exact g.2.2.1)
  exact Or.inl hx

theorem Traversal.bottom (g : Traversal c l a j k) (h : Closes c l a j k f)
    (hy : Potential c p f y) (d : Dart n) (hd : c.dartVertex d = none) : f d = 0 := by
  rcases d with ⟨i, b⟩
  cases b
  · change some (c.vertex i) = none at hd
    contradiction
  change (c.target i).map c.vertex = none at hd
  have ht : c.target i = none := by cases he : c.target i <;> simp [he] at hd ⊢
  have hv : f (i, false) = 0 := by
    have hm : z c i = c.contour.minimum := (c.target_eq_none_iff i).mp ht
    have ha : z c i ≤ z c a := hm.trans_le (c.contour.minimum_le _)
    have hk : z c i ≤ z c k := hm.trans_le (c.contour.minimum_le _)
    have hn' : i ≠ j := by intro h'; rw [h', g.2.1] at ht; contradiction
    have hp : current l (i, false) = 0 := by
      by_contra he
      rcases current_support he with he | he
      all_goals
        obtain ⟨u, hu, _⟩ := g.2.2.2.1 _ he
        change c.target i = _ at hu
        rw [ht] at hu
        contradiction
    simp [h i, hn', hp, chargeAt, levelFlag, ha.not_gt, hk.not_gt]
  have he : y (i, false) - y (i, true) = f (i, false) := hy.2 _
  have ht' : y (i, true) - y (i, false) = f (i, true) := hy.2 _
  linarith only [hv, he, ht']

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
