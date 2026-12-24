import Papers.WP.Proof.RandomGeometry.SphereAnnularCapCoefficients.Product

/-! Original labelled cap subsets give the exact cusp factorial
convolution, with no loss or duplication of cusp labels. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
universe u v w z
namespace WP.V5.Stage1.SphereAnnular
open WP.External WP.V5.Stage1.SphereEdge WP.V5.Stage1.BoundaryGraph
variable {n:ℕ}

/-- Genuine finite histogram of the ORIGINAL labelled subsets. -/
theorem subset_card_histogram (f:ℕ→ℝ):
    (∑S:Finset (Fin n),f S.card)=∑m∈Finset.range (n+1),(n.choose m:ℝ)*f m:=by
  have hu:(Finset.univ:Finset (Finset (Fin n)))=(Finset.univ:Finset (Fin n)).powerset:=by
    ext S
    simp
  rw [hu,Finset.sum_powerset]
  simp_rw [Finset.sum_powersetCard]
  simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

variable {P:WP.PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)

/-- The TWO unstable cap coefficients really vanish in the original
same-G boundary series; no manually truncated series is substituted. -/
theorem cap_coefficient_low_zero (x:Fin 1→ℝ)(m:ℕ)(hm:m<2):
    boundaryCoefficient P G 0 1 x m=0:=by
  change (if WP.Stable 0 (1+m) then
    wpVolume G 0 (1+m) (WP.Task2.CoefficientsWindows.extendBoundaryLengths (1+m) x)/
      ((2*Real.pi^2)^WP.dimension 0 (1+m)*(m.factorial:ℝ)) else 0)=0
  apply ite_eq_right
  change ¬(2<2*0+(1+m))
  omega

/-- Actual original labelled two-cap sum equals the exact coefficient of
K_1*K_1, retaining the original total cusp factorial. -/
theorem labelled_cap_coefficient_convolution (x:Fin 1→ℝ):
    (∑S:StableCaps n,(S.val.card.factorial:ℝ)*((Finset.univ\S.val).card.factorial:ℝ)*
      boundaryCoefficient P G 0 1 x S.val.card*
      boundaryCoefficient P G 0 1 x (Finset.univ\S.val).card)=
    (n.factorial:ℝ)*PowerSeries.coeff n (boundarySeries P G 0 1 x*boundarySeries P G 0 1 x):=by
  let a(m:ℕ):ℝ:=boundaryCoefficient P G 0 1 x m
  let f(m:ℕ):ℝ:=(m.factorial:ℝ)*((n-m).factorial:ℝ)*a m*a (n-m)
  have hzero(S:{S:Finset (Fin n)//¬(2≤S.card ∧2≤(Finset.univ\S).card)}):f S.val.card=0:=by
    by_cases hm:2≤S.val.card
    · have hn:¬2≤(Finset.univ\S.val).card:=fun h=>S.property ⟨hm,h⟩
      have hh:n-S.val.card<2:=by rw [cap_complement_card] at hn;omega
      have hz:a (n-S.val.card)=0:=cap_coefficient_low_zero G x _ hh
      dsimp only [f]
      rw [hz,mul_zero]
    · have hz:a S.val.card=0:=cap_coefficient_low_zero G x _ (by omega)
      dsimp only [f]
      rw [hz,mul_zero,zero_mul]
  have hfull:(∑S:StableCaps n,f S.val.card)=∑S:Finset (Fin n),f S.card:=by
    have h:=Fintype.sum_subtype_add_sum_subtype
      (fun S:Finset (Fin n)=>2≤S.card ∧2≤(Finset.univ\S).card) (fun S=>f S.card)
    have hz:(∑S:{S:Finset (Fin n)//¬(2≤S.card ∧2≤(Finset.univ\S).card)},f S.val.card)=0:=
      Finset.sum_eq_zero (fun S _=>hzero S)
    rw [hz,add_zero] at h
    exact h
  calc
    _=∑S:StableCaps n,f S.val.card:=by
      apply Finset.sum_congr rfl
      intro S _hS
      rw [cap_complement_card]
    _=∑m∈Finset.range (n+1),(n.choose m:ℝ)*f m:=hfull.trans (subset_card_histogram f)
    _=∑m∈Finset.range (n+1),(n.factorial:ℝ)*(a m*a (n-m)):=by
      apply Finset.sum_congr rfl
      intro m hm
      have hmn:m≤n:=by have hh:=Finset.mem_range.mp hm;omega
      have hchoose:(n.choose m:ℝ)*(m.factorial:ℝ)*((n-m).factorial:ℝ)=(n.factorial:ℝ):=by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
      dsimp only [f]
      calc
        _=((n.choose m:ℝ)*(m.factorial:ℝ)*((n-m).factorial:ℝ))*(a m*a (n-m)):=by ring
        _=_:=by rw [hchoose]
    _=(n.factorial:ℝ)*PowerSeries.coeff n (boundarySeries P G 0 1 x*boundarySeries P G 0 1 x):=by
      rw [←Finset.mul_sum,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      change (n.factorial:ℝ)*∑i∈Finset.range (n+1),a i*a (n-i)=
        (n.factorial:ℝ)*∑k∈Finset.range n.succ,
          PowerSeries.coeff k (PowerSeries.mk (boundaryCoefficient P G 0 1 x))*
          PowerSeries.coeff (n-k) (PowerSeries.mk (boundaryCoefficient P G 0 1 x))
      simp only [PowerSeries.coeff_mk]
      rfl

variable {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)

/-- Exact original SAME-G one-edge sphere kernel in the literal cap
coefficient normalization. The global 1/2 is derived, not a new field. -/
theorem actual_sphere_one_edge_cap_coefficient (i0:Fin n)(x:Fin 1→ℝ)(hx:∀i,0≤x i):
    (∑o:T.Orbit 0 n 1,(T.coefficient o).toReal*(T.cut o).volumeProduct G x)=
      (1/2:ℝ)*(2*Real.pi^2)^(n-4)*(n.factorial:ℝ)*
        PowerSeries.coeff n (boundarySeries P G 0 1 x*boundarySeries P G 0 1 x):=by
  calc
    _=(1/2:ℝ)*∑S:StableCaps n,
        (2*Real.pi^2)^(n-4)*(S.val.card.factorial:ℝ)*((Finset.univ\S.val).card.factorial:ℝ)*
          boundaryCoefficient P G 0 1 x S.val.card*
          boundaryCoefficient P G 0 1 x (Finset.univ\S.val).card:=by
      rw [actual_sphere_one_edge_kernel_half T i0 x hx]
      congr 1
      apply Finset.sum_congr rfl
      intro S _hS
      exact cap_volumeProduct_coefficient G S x hx
    _=(1/2:ℝ)*(2*Real.pi^2)^(n-4)*
      (∑S:StableCaps n,(S.val.card.factorial:ℝ)*((Finset.univ\S.val).card.factorial:ℝ)*
        boundaryCoefficient P G 0 1 x S.val.card*
        boundaryCoefficient P G 0 1 x (Finset.univ\S.val).card):=by
      calc
        _=(1/2:ℝ)*((2*Real.pi^2)^(n-4)*
            (∑S:StableCaps n,(S.val.card.factorial:ℝ)*((Finset.univ\S.val).card.factorial:ℝ)*
              boundaryCoefficient P G 0 1 x S.val.card*
              boundaryCoefficient P G 0 1 x (Finset.univ\S.val).card)):=by
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro S _hS
          ring
        _=_:=by ring
    _=_:=by rw [labelled_cap_coefficient_convolution G x];ring

end WP.V5.Stage1.SphereAnnular
