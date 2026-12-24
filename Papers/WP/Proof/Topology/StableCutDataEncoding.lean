import Papers.WP.Proof.Topology.StableCutDataBounds

noncomputable section
open scoped BigOperators

namespace WP.Combinatorics.StableCutData

open WP.External

/-- All original edge and cusp labels survive this bounded numeric encoding. -/
def BoundedCode (g n r : ℕ) :=
  Σ q : Fin (WP.complexity g n + 1),
    (Fin q.val → Fin (g + WP.complexity g n + 1)) ×
      (Fin n → Fin q.val) × (Fin r × Fin 2 → Fin q.val)

def decode {g n r : ℕ} (a : BoundedCode g n r) : MulticurveCutData n r where
  components := a.1.val
  genus := fun c => (a.2.1 c).val
  cuspVertex := a.2.2.1
  edgeVertex := a.2.2.2

def Code (g n r : ℕ) := {a : BoundedCode g n r // Valid g (decode a)}

def encodeBounded {g n r : ℕ} (a : Raw g n r) : BoundedCode g n r :=
  ⟨⟨a.val.components,
    Nat.lt_succ_of_le (components_le a.val a.property.1 a.property.2.2)⟩,
    (fun c => ⟨a.val.genus c,
      Nat.lt_succ_of_le (genus_le a.val a.property.1 a.property.2.2 c)⟩),
    a.val.cuspVertex, a.val.edgeVertex⟩

/-- Equality of the entire original record, including both labelled incidence maps. -/
theorem decode_encodeBounded {g n r : ℕ} (a : Raw g n r) :
    decode (encodeBounded a) = a.val := rfl

def decodeRaw {g n r : ℕ} (a : Code g n r) : Raw g n r := ⟨decode a.val, a.property⟩

def encode {g n r : ℕ} (a : Raw g n r) : Code g n r :=
  ⟨encodeBounded a, by simpa only [decode_encodeBounded] using a.property⟩

theorem encode_decodeBounded {g n r : ℕ} (a : Code g n r) :
    encodeBounded (decodeRaw a) = a.val := by
  rcases a with ⟨⟨⟨q, hq⟩, genus, cusps, edges⟩, hv⟩
  rfl

theorem decode_encode {g n r : ℕ} (a : Raw g n r) : decodeRaw (encode a) = a :=
  Subtype.ext (decode_encodeBounded a)

theorem encode_decode {g n r : ℕ} (a : Code g n r) : encode (decodeRaw a) = a :=
  Subtype.ext (encode_decodeBounded a)

/-- A faithful finite coding, rather than an arbitrary finite subcatalogue. -/
def rawCodeEquiv (g n r : ℕ) : Raw g n r ≃ Code g n r where
  toFun := encode
  invFun := decodeRaw
  left_inv := decode_encode
  right_inv := encode_decode

theorem boundedCode_finite (g n r : ℕ) : Finite (BoundedCode g n r) := by
  unfold BoundedCode
  infer_instance

attribute [instance] boundedCode_finite

theorem code_finite (g n r : ℕ) : Finite (Code g n r) := by
  unfold Code
  infer_instance

attribute [instance] code_finite

theorem raw_finite (g n r : ℕ) : Finite (Raw g n r) :=
  Finite.of_injective (rawCodeEquiv g n r) (rawCodeEquiv g n r).injective

attribute [instance] raw_finite

end WP.Combinatorics.StableCutData
