import Papers.WP.Proof.Local.CutTree.TreeActionHolonomy

/-! Extend a physical primitive shift to its whole actual edge orbit,
with conjugation under the original marked deck action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Local.CutTree

universe u v w
variable {V : Type u} {K : Type v} {Γ : Type w} [Group K] [Group Γ] [MulAction Γ V]
  (ρ : Γ →* K) (a b : V) (k : K)

private def directedOrbitWeight {x y : V}
    (h : orbitDirectedEdge (Γ := Γ) a b x y) : K := ρ h.choose*k*(ρ h.choose)⁻¹

/-- The inverse weight is used for the reversed crossing. Other true
wall families have weight one. -/
def orbitPhysicalWeight (x y : V) : K := by
  classical
  exact if h : orbitDirectedEdge (Γ := Γ) a b x y then directedOrbitWeight ρ a b k h
    else if h : orbitDirectedEdge (Γ := Γ) a b y x then (directedOrbitWeight ρ a b k h)⁻¹
    else 1

variable (hFix : ∀ d : Γ, d • a = a → d • b = b → Commute (ρ d) k)
  (hNoFlip : ¬ orbitDirectedEdge (Γ := Γ) a b b a)

include hNoFlip in
private theorem orbitPhysicalWeight_no_both {x y : V}
    (h : orbitDirectedEdge (Γ := Γ) a b x y) : ¬ orbitDirectedEdge (Γ := Γ) a b y x := by
  rintro ⟨d,ha,hb⟩
  obtain ⟨e,heA,heB⟩ := h
  apply hNoFlip
  refine ⟨e⁻¹*d,?_,?_⟩
  · rw [mul_smul,ha,←heB,inv_smul_smul]
  · rw [mul_smul,hb,←heA,inv_smul_smul]

include hFix in
private theorem directedOrbitWeight_eq {x y : V}
    (h : orbitDirectedEdge (Γ := Γ) a b x y) (d : Γ)
    (ha : d • a = x) (hb : d • b = y) :
    directedOrbitWeight ρ a b k h = ρ d*k*(ρ d)⁻¹ := by
  let e := h.choose
  let f := d⁻¹*e
  have hfA : f • a = a := by
    change (d⁻¹*e) • a = a
    rw [mul_smul,show e • a = x from h.choose_spec.1,←ha,inv_smul_smul]
  have hfB : f • b = b := by
    change (d⁻¹*e) • b = b
    rw [mul_smul,show e • b = y from h.choose_spec.2,←hb,inv_smul_smul]
  have hD := (hFix f hfA hfB).eq
  have hFactor : e = d*f := by dsimp only [f]; group
  change ρ e*k*(ρ e)⁻¹ = _
  rw [hFactor,map_mul,mul_assoc (ρ d),hD,mul_inv_rev]
  group

include hFix in
/-- Every actual lift of the chosen positive directed seam has exactly
the physical translation conjugated by this literal deck element. -/
theorem orbitPhysicalWeight_forward (d : Γ) :
    orbitPhysicalWeight ρ a b k (d • a) (d • b) = ρ d*k*(ρ d)⁻¹ := by
  classical
  have h : orbitDirectedEdge (Γ := Γ) a b (d • a) (d • b) := ⟨d,rfl,rfl⟩
  rw [orbitPhysicalWeight,dite_eq_left h]
  exact directedOrbitWeight_eq ρ a b k hFix h d rfl rfl

include hNoFlip in
/-- The same original wall traversed in the other direction uses the
inverse shift. -/
theorem orbitPhysicalWeight_reverse (x y : V) :
    orbitPhysicalWeight ρ a b k y x = (orbitPhysicalWeight ρ a b k x y)⁻¹ := by
  classical
  by_cases h : orbitDirectedEdge (Γ := Γ) a b x y
  · rw [orbitPhysicalWeight,dite_eq_right (orbitPhysicalWeight_no_both a b hNoFlip h),dite_eq_left h,
      orbitPhysicalWeight,dite_eq_left h]
  · by_cases h' : orbitDirectedEdge (Γ := Γ) a b y x
    · rw [orbitPhysicalWeight,dite_eq_left h',orbitPhysicalWeight,dite_eq_right h,dite_eq_left h',inv_inv]
    · simp [orbitPhysicalWeight,h,h']

include hFix hNoFlip in
/-- Literal deck translates carry the full original directed weights
by conjugation with their original marked image. -/
theorem orbitPhysicalWeight_equivariant (d : Γ) (x y : V) :
    orbitPhysicalWeight ρ a b k (d • x) (d • y) =
      ρ d * orbitPhysicalWeight ρ a b k x y * (ρ d)⁻¹ := by
  classical
  have hGet (x y : V) : orbitDirectedEdge (Γ := Γ) a b (d • x) (d • y) ↔ orbitDirectedEdge (Γ := Γ) a b x y := by
    constructor
    · rintro ⟨e,ha,hb⟩
      exact ⟨d⁻¹*e,by rw [mul_smul,ha,inv_smul_smul],by rw [mul_smul,hb,inv_smul_smul]⟩
    · rintro ⟨e,ha,hb⟩
      exact ⟨d*e,by rw [mul_smul,ha],by rw [mul_smul,hb]⟩
  have hForward (x y : V) (h : orbitDirectedEdge (Γ := Γ) a b x y) :
      orbitPhysicalWeight ρ a b k (d • x) (d • y) =
        ρ d * orbitPhysicalWeight ρ a b k x y * (ρ d)⁻¹ := by
    obtain ⟨e,ha,hb⟩ := h
    rw [←ha,←hb,←mul_smul,←mul_smul,orbitPhysicalWeight_forward ρ a b k hFix,
      orbitPhysicalWeight_forward ρ a b k hFix,map_mul]
    group
  by_cases h : orbitDirectedEdge (Γ := Γ) a b x y
  · exact hForward x y h
  · by_cases h' : orbitDirectedEdge (Γ := Γ) a b y x
    · have he := hForward y x h'
      rw [orbitPhysicalWeight_reverse ρ a b k hNoFlip (d • x) (d • y),
        orbitPhysicalWeight_reverse ρ a b k hNoFlip x y] at he
      rw [←inv_inv (orbitPhysicalWeight ρ a b k (d • x) (d • y)),he]
      group
    · simp [orbitPhysicalWeight,h,h',mt (hGet x y).mp h,mt (hGet y x).mp h']

#print axioms orbitPhysicalWeight_forward
#print axioms orbitPhysicalWeight_reverse
#print axioms orbitPhysicalWeight_equivariant

end WP.V5.Local.CutTree
