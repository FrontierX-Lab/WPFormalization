import Papers.WP.Proof.AlgebraicGeometry.ActualComplexIntegralCompactness

/-! The finite diagonal gives compactness of complex comparisons.
Convergence is expressed by the actual global regular functions on each
affine. No topological properness assumption on complex points is made. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

variable {I : Type} {S T W B : Scheme.{0}}

private theorem pushout_generated {A B C D : CommRingCat.{0}} {f : A ⟶ B} {g : A ⟶ C}
    {p : B ⟶ D} {q : C ⟶ D} (H : IsPushout f g p q)
    (V : Subring D) (hp : ∀ r, p r ∈ V) (hq : ∀ r, q r ∈ V) (r : D) : r ∈ V := by
  let j : CommRingCat.of V ⟶ D := CommRingCat.ofHom V.subtype
  let a : B ⟶ CommRingCat.of V := CommRingCat.ofHom (p.hom.codRestrict V hp)
  let b : C ⟶ CommRingCat.of V := CommRingCat.ofHom (q.hom.codRestrict V hq)
  have h : f ≫ a = g ≫ b := by
    apply CommRingCat.hom_ext
    exact RingHom.ext fun x => Subtype.ext (ConcreteCategory.congr_hom H.w x)
  have he : H.desc a b h ≫ j = 𝟙 D := by
    apply H.hom_ext
    · rw [← Category.assoc, H.inl_desc, Category.comp_id]
      rfl
    · rw [← Category.assoc, H.inr_desc, Category.comp_id]
      rfl
  have hr : j (H.desc a b h r) = r := ConcreteCategory.congr_hom he r
  exact hr ▸ (show j (H.desc a b h r) ∈ V from (H.desc a b h r).property)

def PointLimit (w : I → Point W) (l : Filter I) (a : Point W) : Prop :=
  ∀ s, Tendsto (fun i => complexPointEval (w i) s) l (𝓝 (complexPointEval a s))

theorem PointLimit.comp {l : Filter I} {w : I → Point W} {a : Point W}
    (h : PointLimit w l a) (f : W ⟶ T) : PointLimit (fun i => w i ≫ f) l (a ≫ f) := by
  intro r
  simp only [← eval_comp, RingHom.comp_apply]
  exact h _

theorem PointLimit.unique [IsAffine W] {l : Filter I} [l.NeBot] {w : I → Point W}
    {a b : Point W} (h : PointLimit w l a) (h' : PointLimit w l b) : a = b :=
  eval_injective (RingHom.ext fun r => tendsto_nhds_unique (h r) (h' r))

theorem PointLimit.congr {l : Filter I} {w v : I → Point W} {a : Point W}
    (h : PointLimit w l a) (e : w =ᶠ[l] v) : PointLimit v l a := by
  intro r
  apply (h r).congr'
  filter_upwards [e] with i hi
  rw [hi]

private def converging (v : I → Point T) (l : Filter I) : Subring Γ(T, ⊤) where
  carrier := {r | ∃ a : ℂ, Tendsto (fun i => complexPointEval (v i) r) l (𝓝 a)}
  zero_mem' := ⟨0, by simp only [map_zero]; exact tendsto_const_nhds⟩
  one_mem' := ⟨1, by simp only [map_one]; exact tendsto_const_nhds⟩
  add_mem' := by
    rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by simpa using ha.add hb⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, by simpa using ha.mul hb⟩
  neg_mem' := by
    rintro _ ⟨a, ha⟩
    exact ⟨-a, by simpa using ha.neg⟩

theorem finite_pair_limit [IsAffine S] [IsAffine T] [IsAffine B] [IsAffine W]
    {p : S ⟶ B} {q : T ⟶ B} (r : W ⟶ pullback p q) [IsFinite r]
    {w : I → Point W} {l : Ultrafilter I} {x : Point S} {y : Point T}
    (hx : PointLimit (fun i => w i ≫ r ≫ pullback.fst p q) l x)
    (hy : PointLimit (fun i => w i ≫ r ≫ pullback.snd p q) l y) :
    ∃ z : Point W, PointLimit w l z ∧ z ≫ r ≫ pullback.fst p q = x ∧
      z ≫ r ≫ pullback.snd p q = y := by
  let v : I → Point (pullback p q) := fun i => w i ≫ r
  have h (t : Γ(pullback p q, ⊤)) : t ∈ converging v l := by
    apply pushout_generated (isPushout_appTop_of_isPullback (IsPullback.of_hasPullback p q))
    · intro a
      refine ⟨complexPointEval x a, ?_⟩
      simp only [v, complexPointEval_comap, Category.assoc]
      exact hx a
    · intro b
      refine ⟨complexPointEval y b, ?_⟩
      simp only [v, complexPointEval_comap, Category.assoc]
      exact hy b
  have ha (t : Γ(pullback p q, ⊤)) : ∃ a : ℂ,
      Tendsto (fun i => complexPointEval (w i) (r.appTop.hom t)) l (𝓝 a) := by
    simp only [← RingHom.comp_apply, eval_comp]
    exact h t
  obtain ⟨b, hb⟩ := integral_limit (w := fun i => complexPointEval (w i))
    r.finite_appTop.to_isIntegral ha
  have hz : PointLimit w l (ofEval b) := by
    intro s
    rw [eval_ofEval]
    exact hb s
  exact ⟨_, hz, (hz.comp _).unique hx, (hz.comp _).unique hy⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
