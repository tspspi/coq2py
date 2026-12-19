Require Import Reals Arith PArith.
Require Coq.extraction.Extraction.
Open Scope R_scope.
Definition power_name_nat(n m:nat):nat:=Nat.pow n m.
Definition power_name_positive(n m:positive):positive:=Pos.pow n m.
Definition power_name_real(x:R):R:=x^2.
Definition power_name_zero(x:R):R:=x^0.
Definition power_name_one(x:R):R:=x^1.
Definition power_name_four(x:R):R:=x^4.
Definition power_name_variable(x:R)(n:nat):R:=x^n.
Extraction Language JSON.
Extraction "power_names.json" power_name_nat power_name_positive power_name_real power_name_zero power_name_one power_name_four power_name_variable.
