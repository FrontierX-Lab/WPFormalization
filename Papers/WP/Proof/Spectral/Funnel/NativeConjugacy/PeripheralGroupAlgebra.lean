import Mathlib

/-! Exact third-cuff conjugacy for BOTH real sign branches. Only group
identities are used; no physical boundary recognition is assumed. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.NativeCoreConjugacyProof
variable {G : Type*} [Group G]

lemma pair_product_peripheral (C X Y A B : G)
    (h : (C*X*C⁻¹=A ∧ C*Y*C⁻¹=B) ∨ (C*X*C⁻¹=A⁻¹ ∧ C*Y*C⁻¹=B⁻¹)) :
    ∃ d : G, d∈Subgroup.closure {A,B} ∧
      (C*(X*Y)*C⁻¹=d*(A*B)*d⁻¹ ∨ C*(X*Y)*C⁻¹=d*(A*B)⁻¹*d⁻¹) := by
  rcases h with ⟨hX,hY⟩|⟨hX,hY⟩
  · refine ⟨1,Subgroup.one_mem _,Or.inl ?_⟩
    calc
      _=(C*X*C⁻¹)*(C*Y*C⁻¹) := by group
      _=_ := by rw [hX,hY]; group
  · refine ⟨A⁻¹,(Subgroup.closure {A,B}).inv_mem (Subgroup.subset_closure (Or.inl rfl)),Or.inr ?_⟩
    calc
      _=(C*X*C⁻¹)*(C*Y*C⁻¹) := by group
      _=_ := by rw [hX,hY]; group

lemma pair_inverse_product_peripheral (C X Y A B : G)
    (h : (C*X*C⁻¹=A ∧ C*Y*C⁻¹=B) ∨ (C*X*C⁻¹=A⁻¹ ∧ C*Y*C⁻¹=B⁻¹)) :
    ∃ d : G, d∈Subgroup.closure {A,B} ∧
      (C*(X*Y)⁻¹*C⁻¹=d*(A*B)*d⁻¹ ∨ C*(X*Y)⁻¹*C⁻¹=d*(A*B)⁻¹*d⁻¹) := by
  obtain ⟨d,hd,he|he⟩:=pair_product_peripheral C X Y A B h
  · refine ⟨d,hd,Or.inr ?_⟩
    calc
      _=(C*(X*Y)*C⁻¹)⁻¹ := by group
      _=_ := by rw [he]; group
  · refine ⟨d,hd,Or.inl ?_⟩
    calc
      _=(C*(X*Y)*C⁻¹)⁻¹ := by group
      _=_ := by rw [he]; group

lemma same_unoriented_conjugates (H : Subgroup G) (a b : H) (k : G)
    (ha : ∃ d : H, a.val=d.val*k*d.val⁻¹ ∨ a.val=d.val*k⁻¹*d.val⁻¹)
    (hb : ∃ e : H, b.val=e.val*k*e.val⁻¹ ∨ b.val=e.val*k⁻¹*e.val⁻¹) :
    ∃ d : H, b=d*a*d⁻¹ ∨ b=d*a⁻¹*d⁻¹ := by
  rcases ha with ⟨d,hd|hd⟩ <;> rcases hb with ⟨e,he|he⟩
  · refine ⟨e*d⁻¹,Or.inl ?_⟩
    apply Subtype.ext
    change b.val=(e.val*d.val⁻¹)*a.val*(e.val*d.val⁻¹)⁻¹
    rw [he,hd]
    group
  · refine ⟨e*d⁻¹,Or.inr ?_⟩
    apply Subtype.ext
    change b.val=(e.val*d.val⁻¹)*a.val⁻¹*(e.val*d.val⁻¹)⁻¹
    rw [he,hd]
    group
  · refine ⟨e*d⁻¹,Or.inr ?_⟩
    apply Subtype.ext
    change b.val=(e.val*d.val⁻¹)*a.val⁻¹*(e.val*d.val⁻¹)⁻¹
    rw [he,hd]
    group
  · refine ⟨e*d⁻¹,Or.inl ?_⟩
    apply Subtype.ext
    change b.val=(e.val*d.val⁻¹)*a.val*(e.val*d.val⁻¹)⁻¹
    rw [he,hd]
    group

/-- The entire represented group follows from the genuine geometric basis,
not a supplied equality of the desired actual model groups. -/
lemma range_eq_projected_closure {H K : Type*} [Group H] [Group K]
    (f : G →* H) (pi : K →* H) (a b : G) (X Y : K)
    (hgen : Subgroup.closure {a,b}=⊤) (hX : pi X=f a) (hY : pi Y=f b) :
    f.range=(Subgroup.closure {X,Y}).map pi := by
  calc
    f.range=(⊤ : Subgroup G).map f := f.range_eq_map
    _=(Subgroup.closure {a,b}).map f := by rw [hgen]
    _=Subgroup.closure {f a,f b} := by rw [MonoidHom.map_closure,Set.image_pair]
    _=Subgroup.closure {pi X,pi Y} := by rw [hX,hY]
    _=(Subgroup.closure {X,Y}).map pi := by rw [MonoidHom.map_closure,Set.image_pair]

lemma solve_peripheral_conjugacy (P T A Q D : G)
    (hQ : T=Q*P*Q⁻¹ ∨ T=Q*P⁻¹*Q⁻¹)
    (hD : T=D*A*D⁻¹ ∨ T=D*A⁻¹*D⁻¹) :
    P=(Q⁻¹*D)*A*(Q⁻¹*D)⁻¹ ∨ P=(Q⁻¹*D)*A⁻¹*(Q⁻¹*D)⁻¹ := by
  rcases hQ with hQ|hQ
  · have hP : P=Q⁻¹*T*Q := by rw [hQ]; group
    rcases hD with hD|hD
    · exact Or.inl (by rw [hP,hD]; group)
    · exact Or.inr (by rw [hP,hD]; group)
  · have hP : P=Q⁻¹*T⁻¹*Q := by rw [hQ]; group
    rcases hD with hD|hD
    · exact Or.inr (by rw [hP,hD]; group)
    · exact Or.inl (by rw [hP,hD]; group)

end WP.V5.Spectral.NativeCoreConjugacyProof
