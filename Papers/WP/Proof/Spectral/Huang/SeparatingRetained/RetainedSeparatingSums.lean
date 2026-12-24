import Papers.WP.Proof.Spectral.Huang.SeparatingRetained.RetainedSeparatingEndpoints

noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External RawFollowup Finset

/-- The finite retained sum over the genus/cusp-independent endpoint alphabet. -/
def retainedSeparatingEndpointSum {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {R g n : ℕ} (hg : R+3 ≤ g) (x : ℝ) : ℝ :=
  ∑ e : AvailableRetainedEndpoint R n,
    separatingWeight G (retainedEndpointAllocation hg e).val x

lemma retainedSeparating_sum_reindex {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {R g n : ℕ} (hg : R+3 ≤ g) (hN : 2*R < ambientFactorialIndex g n) (x : ℝ) :
    (∑ q : RetainedSeparatingAllocation R g n, separatingWeight G q.val x) =
      retainedSeparatingEndpointSum G (n:=n) hg x := by
  apply Fintype.sum_equiv (retainedSeparatingEquiv hg hN)
  intro q
  change separatingWeight G q.val x =
    separatingWeight G (retainedEndpointAllocation hg (retainedEndpointCode q)).val x
  rw [retainedEndpointAllocation_code]

/-- Pure finite decomposition; no asymptotic or positivity premise is used. -/
theorem orderedSeparatingTail_retained_split {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) {R g n : ℕ} (hg : R+3 ≤ g)
    (hN : 2*R < ambientFactorialIndex g n) (x : ℝ) :
    orderedSeparatingTail G g n 0 x = retainedSeparatingEndpointSum G (n:=n) hg x +
      orderedSeparatingTail G g n (R+1) x := by
  rw [←retainedSeparating_sum_reindex G hg hN x]
  have hsum : (∑q∈(univ:Finset (SeparatingAllocation g n)).filter
        (fun q => separatingDeficit q≤R),separatingWeight G q x) =
      ∑q:RetainedSeparatingAllocation R g n,separatingWeight G q.val x :=
    Finset.sum_subtype (p:=fun q : SeparatingAllocation g n => separatingDeficit q≤R)
      (univ.filter (fun q : SeparatingAllocation g n => separatingDeficit q≤R))
      (fun q => by simp) (fun q : SeparatingAllocation g n => separatingWeight G q x)
  rw [←hsum,Finset.sum_filter]
  unfold orderedSeparatingTail
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro q _
  by_cases h : separatingDeficit q ≤ R
  · simp [h,show ¬ R+1 ≤ separatingDeficit q by omega]
  · simp [h,show R+1 ≤ separatingDeficit q by omega]

lemma choose_cast_eq_descFactorial (n a : ℕ) :
    (Nat.choose n a : ℝ) = (n.descFactorial a:ℝ)/(a.factorial:ℝ) := by
  have hf : (a.factorial:ℝ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  apply (eq_div_iff hf).2
  have hh := Nat.descFactorial_eq_factorial_mul_choose n a
  have hr : (n.descFactorial a:ℝ) = (a.factorial:ℝ)*(Nat.choose n a:ℝ) := by
    exact_mod_cast hh
  linarith

def endpointSmallBoundaryVolume {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {R n : ℕ} (e : AvailableRetainedEndpoint R n) (x : ℝ) : ℝ :=
  wpVolume G e.val.2.val.1 (e.val.2.val.2+1)
    (Fin.append (fun _ => 0) (fun _ : Fin 1 => x))

def endpointGiantBoundaryRatio {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {R n : ℕ} (g : ℕ) (e : AvailableRetainedEndpoint R n) (x : ℝ) : ℝ :=
  wpVolume G (g-e.val.2.val.1) (n-e.val.2.val.2+1)
    (Fin.append (fun _ => 0) (fun _ : Fin 1 => x)) / cuspVolume G g n

/-- Exact ordered weight factorization. The side bit accounts for both placements. -/
theorem retainedSeparatingWeight_factorization {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) {R g n : ℕ} (hg : R+3 ≤ g)
    (e : AvailableRetainedEndpoint R n) (x : ℝ) :
    separatingWeight G (retainedEndpointAllocation hg e).val x =
      (Nat.choose n e.val.2.val.2:ℝ) * endpointSmallBoundaryVolume G e x *
        endpointGiantBoundaryRatio G g e x := by
  have hh := e.val.2.val.1.isLt
  have hn := e.property
  have hs : (e.val.2.val.1:ℕ) ≤ g := by omega
  unfold retainedEndpointAllocation
  split_ifs
  · dsimp only [separatingWeight,endpointSmallBoundaryVolume,endpointGiantBoundaryRatio]
    ring
  · dsimp only [separatingWeight,endpointSmallBoundaryVolume,endpointGiantBoundaryRatio]
    rw [Nat.sub_sub_self hn]
    simp only [Nat.sub_sub_self hs,Nat.choose_symm hn]
    ring

lemma retainedSeparatingWeight_descFactorial {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) {R g n : ℕ} (hg : R+3 ≤ g)
    (e : AvailableRetainedEndpoint R n) (x : ℝ) :
    separatingWeight G (retainedEndpointAllocation hg e).val x =
      ((n.descFactorial e.val.2.val.2:ℝ)/(e.val.2.val.2.val.factorial:ℝ)) *
        endpointSmallBoundaryVolume G e x * endpointGiantBoundaryRatio G g e x := by
  rw [retainedSeparatingWeight_factorization,choose_cast_eq_descFactorial]

/-- The giant factorial index drops by exactly the small component complexity. -/
lemma retainedGiant_factorial_index {R g n : ℕ} (hg : R+3 ≤ g)
    (e : AvailableRetainedEndpoint R n) :
    ambientFactorialIndex (g-e.val.2.val.1) (n-e.val.2.val.2+1) =
      ambientFactorialIndex g n - (2*(e.val.2.val.1:ℕ)+(e.val.2.val.2:ℕ)-1) := by
  have hh := e.val.2.val.1.isLt
  have ha := e.property
  have hs := e.val.2.property.1
  have hd := e.val.2.property.2
  unfold ambientFactorialIndex
  omega

end WP.V5.Spectral.RetainedProof
