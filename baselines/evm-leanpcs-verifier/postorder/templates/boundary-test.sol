// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.37;
import "../contracts/TraversalCheck.sol";

contract TraversalBoundary {
    TraversalCheck checker = new TraversalCheck();

    function tree(uint d, bool uniform) internal pure returns (bytes32[] memory nodes) {
        uint n=1<<d;
        nodes=new bytes32[](n*2);
        for(uint i; i<n; i++) nodes[n+i]=keccak256(abi.encode(uniform?0:i));
        for(uint i=n-1; i>0; i--) nodes[i]=keccak256(abi.encode(nodes[i*2],nodes[i*2+1]));
    }

    function emitProof(bytes32[] memory nodes,uint i,uint h,uint mask)
        internal pure returns (bytes memory data) {
        if(h==0) return "";
        uint half=1<<(h-1);
        uint l=mask&((1<<half)-1);
        uint r=mask>>half;
        if(l==0) return bytes.concat(emitProof(nodes,i*2+1,h-1,r),nodes[i*2]);
        if(r==0) return bytes.concat(emitProof(nodes,i*2,h-1,l),nodes[i*2+1]);
        return bytes.concat(emitProof(nodes,i*2,h-1,l),emitProof(nodes,i*2+1,h-1,r));
    }

    function runSet(uint d,uint mask,bool uniform) internal view {
        uint n=1<<d;
        bytes32[] memory nodes=tree(d,uniform);
        uint size;
        for(uint i; i<n; i++) if(mask>>i&1==1) size++;
        uint[] memory ids=new uint[](size);
        bytes32[] memory leaves=new bytes32[](size);
        uint q;
        for(uint i; i<n; i++) if(mask>>i&1==1) {
            ids[q]=i;
            leaves[q++]=nodes[n+i];
        }
        bytes memory raw=emitProof(nodes,1,d,mask);
        bytes memory proof=bytes.concat(bytes2(uint16(raw.length/32)),raw);
        require(checker.check(nodes[1],d,ids,leaves,proof));
    }

    function testSmallCompleteTrees() public view {
        for(uint d; d<=3; d++) for(uint mask=1; mask<1<<(1<<d); mask++)
            runSet(d,mask,false);
        runSet(4,0x30c5,false);
        runSet(4,0x0101,true);
        runSet(4,0xfffe,true);
    }

    function testGuards() public view {
        uint[] memory one=new uint[](1);
        bytes32[] memory h=new bytes32[](1);
        h[0]=keccak256("leaf");
        require(checker.check(h[0],0,one,h,hex"0000"));
        require(!checker.check(h[0],0,one,h,hex"0001"));
        require(!checker.check(h[0],0,one,h,hex"000000"));
        require(!checker.check(h[0],0,new uint[](0),new bytes32[](0),hex"0000"));
        one[0]=1;
        require(!checker.check(h[0],0,one,h,hex"0000"));
        uint[] memory ids=new uint[](2);
        bytes32[] memory leaves=new bytes32[](2);
        leaves[0]=keccak256("a");
        leaves[1]=keccak256("b");
        bytes32 root=keccak256(abi.encode(leaves[0],leaves[1]));
        require(!checker.check(root,1,ids,leaves,hex"0000"));
        ids[0]=1;
        require(!checker.check(root,1,ids,leaves,hex"0000"));
        ids[0]=0;
        ids[1]=1;
        require(checker.check(root,1,ids,leaves,hex"0000"));
    }
}
