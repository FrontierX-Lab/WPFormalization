import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingFineFibre

/-! Every coarsened root boundary is one of its three retained ends. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.External
variable {g n r : ℕ} {i : Fin n} {D E : MulticurveCutData n r}

namespace Star

variable {q b : ℕ} {ι : Fin q ↪ Fin r} {old : Fin b → Fin n}

namespace Fine

variable {C : MulticurveCutData n q} (P : Fine D i ι old) (f : D.Gluing ι C)

def pull : C.Boundary (C.cuspVertex i) → D.Boundary (D.cuspVertex i)
  | .inl t => .inl ⟨t.val,P.cusp_pull f t.property⟩
  | .inr ⟨(e,u),h⟩ => .inr ⟨(ι e,if f.flip e then u.rev else u),P.edge_pull f h⟩

theorem pull_injective : Injective (P.pull f) := by
  rintro (a|⟨⟨e,u⟩,h⟩) (b|⟨⟨d,v⟩,k⟩) he
  · have hh := Sum.inl.inj (show Sum.inl ⟨a.val,P.cusp_pull f a.property⟩ =
        (Sum.inl ⟨b.val,P.cusp_pull f b.property⟩ : D.Boundary _) from he)
    have eq : a.val = b.val := Subtype.mk.inj hh
    exact congrArg Sum.inl (Subtype.ext eq)
  · cases he
  · cases he
  have hh : (ι e,if f.flip e then u.rev else u) = (ι d,if f.flip d then v.rev else v) :=
    congrArg Subtype.val (Sum.inr.inj he)
  obtain ⟨ht,hv⟩ := Prod.mk.inj hh
  obtain rfl := ι.injective ht
  have hu : u = v := by
    split at hv
    · exact Fin.rev_injective hv
    exact hv
  subst v
  rfl

include P f in
theorem bound : 2 * C.genus (C.cuspVertex i) + C.boundaryCount (C.cuspVertex i) ≤ 3 := by
  rw [P.genus f,mul_zero,zero_add,← P.count]
  exact Fintype.card_le_of_injective _ (P.pull_injective f)

end Fine
end Star
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
