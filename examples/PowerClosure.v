Require Import Reals.
Require Coq.extraction.Extraction.
Open Scope R_scope.
Definition power_closure_cube(x:R):R:=x^3.
Definition power_closure_linked(x:R):R:=power_closure_cube x+1.
Definition power_closure_variable_helper(x:R)(n:nat):R:=x^n.
Definition power_closure_variable(x:R)(n:nat):R:=power_closure_variable_helper x n+1.
Extraction Language JSON.
Extraction "power_closure.json" power_closure_cube power_closure_linked power_closure_variable.
